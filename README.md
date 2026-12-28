# No three in line in a ten by ten by ten lattice cube

## Side-ten bound

A finite set of points with all three coordinates in {0, …, 9} and no three distinct points on a common real affine line has at most **190 points**. All spacings count. No symmetry condition is imposed on the set. The proof establishes an upper bound, with no assertion that the bound can be attained.

The main theorem is `ElasticCube.upper10 : Upper 10 190` in `Full10.lean`. The only arguments after expanding the definition are the finite set and its geometric admissibility. The expanded corollary in `Result10.lean` spells out the coordinate and real-line conditions.

## Exhaustive proof

1. A coordinate line can have at most two selected points. A coordinate plane therefore contains at most 20. If there were more than 190 selected points, some plane would have to be full in each of the three directions. Coordinate reflections and permutations reduce these heights to 35 sorted triples in the lower half of the cube.
2. In a full plane every row and column contains exactly two points. A board can be built one row at a time. The parent of a viable child still satisfies the preceding row conditions. Every distinct child uses a different transition out of a listed parent. The proof checks an upper count on the transitions and verifies enough distinct viable children to exhaust them. The final covering list has 1,135 entries.
3. Two perpendicular sections agree along their common coordinate line. Counts by intersection pattern give a bound for each height triple. The proof checks that the proposed matching tables are valid, strictly ordered and large enough to attain the bound. Their combined width is 1,929,180.
4. A forced collinear triple excludes 1,612,047 matches. In each remaining case the selected sites in the full planes form a set F. A site on no full plane may still be excluded if it lies on a line through two forced sites. The remaining candidates are covered by a set U. Leaving some impossible sites in U is safe. The bit-routing proof associates every surviving match with a verified budget.
5. Use nonnegative integer weights y on 1,840 verified lines and let c(p) be the sum of incident weights at p. A completion S satisfies

```text
63 |S| ≤ 63 |F| + Σℓ (2 − |F ∩ ℓ|) yℓ + Σp∈U max(0, 63 − c(p)).
```

Each selected point outside F receives its incident weight and its shortfall, at least 63 units. On a line ℓ there are at most 2 − |F ∩ ℓ| additional selected points. The kernel checks that the right side is strictly below 12,033 for each of 317,133 weighted cases. The packed arithmetic proof prevents borrowing or carrying between cases.

## How storage is bounded

Only the representation and partition change. The same proof obligation holds on every case. The 62 blocks contain at most 8,192 weighted columns each. Rejected matches are represented separately. Each closing module privately imports its numerical witnesses and exports a theorem for its matched block. The height proof needs only the block and that theorem. The included verifier releases the intermediate build products after the block has passed. All Lean inputs remain present.

## Replay

Use Linux with Python 3.11 or later and the pinned Lean 4.37.1 toolchain. Run these commands in the project root.

```bash
sha256sum -c SHA256SUMS
lake exe cache get
lake env python3 verify.py --fresh
```

One block worker is the default. For an interrupted run, omit `--fresh` to reuse local proof objects tracked by source and import hashes. Use `--keep` for a full cache if disk space permits. The standard Lake targets are also configured. A full Lake build retains more intermediate files. A smaller replay is `lake env python3 verify.py Height10_034`.

The default replay builds Solution and the expanded statement. Logs are stored in `.verify`. The special statement placeholder in `Challenge.lean` is used only by Comparator and is absent from the solution's imports. Expect exactly `propext`, `Classical.choice` and `Quot.sound` in the final reports.

## Evidence and scope

The CSV files enumerate the case and block counts. The axiom log covers every closing theorem, every height and the conclusion. The measured-step log contains timings, peak resident memory in MiB and source digests for the recorded steps, excluding some early tests. These measurements come from an incremental local build, with varying concurrency and reuse of checked shared modules. The build used compiled Lean literal readers for some inputs to accelerate parsing. They supply data and never prove the numerical assertions. The replay needs no special library for these readers. Every mathematical obligation is checked by Lean.

The solution has 591 local modules. No external data archive, optimizer or numerical verifier is needed to run the Lean proof. The author and license carry forward from the previous cube project, with AI contributions declared in the metadata. Independent review, hosted acceptance and registration are outside this local verification record.
