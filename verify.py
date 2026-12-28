#!/usr/bin/env python3
"""Check the cube proof with Lean and reclaim per-block build products."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
OUT = ROOT / ".verify"
PATTERN = re.compile(rb"^(?:public +)?(?:meta +)?import +(?:all +)?([A-Za-z0-9_.]+) *$", re.M)
CHUNK = re.compile(r"^(Weights|Check|Match|Reject|Wire|Select|Close)(1[01]_\d{3}_\d+)$")
LOCAL = ("Init", "Std", "Mathlib", "Lean", "Lake")
BUILT = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")


def path(base, name, suffix):
    return base / (name.replace(".", "/") + suffix)


def inventory(targets, base=ROOT):
    deps, keys = {}, {}
    def collect(m):
        if m in keys:
            return
        data = path(base, m, ".lean").read_bytes()
        imports = [s.decode() for s in PATTERN.findall(data)]
        deps[m] = [d for d in imports if d.split(".")[0] not in LOCAL]
        for d in deps[m]:
            collect(d)
        keys[m] = sha256(data + b"".join(keys[d] for d in deps[m])).digest()
    for target in targets:
        collect(target)
    return deps, keys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", nargs="*", default=["Solution", "Result10"])
    parser.add_argument("--fresh", action="store_true", help="ignore the incremental cache")
    parser.add_argument("--keep", action="store_true", help="retain all block intermediates")
    parser.add_argument("-j", "--jobs", type=int, default=1, help="parallel block jobs")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("Choose at least one job")
    os.chdir(ROOT)
    OUT.mkdir(exist_ok=True)
    version = subprocess.check_output(["lean", "--version"])
    print(version.decode().strip(), flush=True)
    seed = (version + (ROOT/"lake-manifest.json").read_bytes() + Path(__file__).read_bytes())
    env = dict(os.environ, LEAN_PATH=str(OUT)+os.pathsep+os.environ.get("LEAN_PATH", ""))
    deps, keys = inventory(args.targets)
    groups = {}
    base = []
    final = []
    for m in keys:
        mo = CHUNK.fullmatch(m)
        if mo:
            groups.setdefault(mo[2], []).append(m)
        elif m.startswith(("Height1","Join1","Result1","Full1")) or m in ["Solution"]:
            final.append(m)
        else:
            base.append(m)
    def marker(m):
        return path(OUT, m, ".done")
    def hit(m):
        if args.fresh or not marker(m).exists():
            return False
        return (marker(m).read_text() == sha256(seed+keys[m]).hexdigest()
                and all(path(OUT,m,s).exists() for s in BUILT)
                and path(OUT,m,".log").exists())
    def compile_one(m):
        if hit(m):
            return
        marker(m).parent.mkdir(parents=True, exist_ok=True)
        marker(m).unlink(missing_ok=True)
        log = path(OUT, m, ".log")
        start = time.monotonic()
        with log.open("wb") as f:
            job = subprocess.run(["lean","-j1","-s32768","-o",str(path(OUT,m,".olean")),
                                  str(path(Path("."),m,".lean"))],
                                 env=env, stdout=f, stderr=subprocess.STDOUT)
        print(m,round(time.monotonic()-start,2),"s",job.returncode,flush=True)
        if job.returncode:
            print(log.read_bytes()[:2500].decode(errors="replace"),file=sys.stderr)
            raise RuntimeError("Lean failed in "+m+". See "+str(log))
        if m.startswith(("Close1","Height1","Full1","Result1")) or m=="Solution":
            text=log.read_text()
            lines=[line for line in text.splitlines() if "depends on axioms:" in line]
            if not lines or "sorry" in text:
                raise RuntimeError("Missing or invalid axiom report in "+m)
            for line in lines:
                tail=line.split("depends on axioms: ",1)[1].strip()
                if set(tail.strip("[]").split(", ")) - {"propext","Classical.choice","Quot.sound"}:
                    raise RuntimeError("Unexpected axiom in "+m)
        marker(m).write_text(sha256(seed+keys[m]).hexdigest())
    def block(item):
        suffix, parts = item
        anchor, conclusion = "Match"+suffix, "Close"+suffix
        keep = args.keep or conclusion not in parts or any(t in parts for t in args.targets)
        if not keep and hit(anchor) and hit(conclusion):
            return
        for m in parts:
            compile_one(m)
        if not keep:
            # Only the two public modules are needed to prove a height.
            # Reclaim disposable compiler outputs here. Never change a proof source.
            for m in parts:
                if m not in (anchor,conclusion):
                    for ext in BUILT:
                        path(OUT,m,ext).unlink(missing_ok=True)
    for m in base:
        compile_one(m)
    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        for _ in workers.map(block,groups.items()):
            pass
    for m in final:
        compile_one(m)
    for target in args.targets:
        print(path(OUT,target,".log").read_text(),end="")
    print(f"{len(keys)} local modules checked or reused. Logs are in .verify.")


if __name__ == "__main__":
    main()
