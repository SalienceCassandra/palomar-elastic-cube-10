module

public import Std

@[expose] public section

local notation "ℕ" => Nat
local notation "ℤ" => Int

/-! Source file ElasticCube/Check.lean -/

namespace ElasticCube

structure Pt where
  x : Nat
  y : Nat
  z : Nat
deriving DecidableEq, Repr

end ElasticCube

/-! Source file ElasticCube/Lift.lean -/

namespace ElasticCube

inductive Axis where | X | Y | Z
def coord : Axis → Pt → ℕ
  | .X, p => p.x
  | .Y, p => p.y
  | .Z, p => p.z

end ElasticCube

/-! Source file ElasticCube/Cover.lean -/

namespace ElasticCube

def delta (p q : Pt) : ℤ :=
  if p.x ≠ q.x then (q.x : ℤ) - p.x
  else if p.y ≠ q.y then (q.y : ℤ) - p.y else (q.z : ℤ) - p.z

def aligned (p q r : Pt) : Bool :=
  let d := delta p q
  let e := if p.x ≠ q.x then (r.x : ℤ) - p.x
           else if p.y ≠ q.y then (r.y : ℤ) - p.y else (r.z : ℤ) - p.z
  decide (p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ d ≠ 0 ∧
    ((r.x : ℤ) - p.x)*d = e*((q.x : ℤ) - p.x) ∧
    ((r.y : ℤ) - p.y)*d = e*((q.y : ℤ) - p.y) ∧
    ((r.z : ℤ) - p.z)*d = e*((q.z : ℤ) - p.z))

end ElasticCube

/-! Source file Ray.lean -/

namespace ElasticCube

/-- Row-major coding of a lattice point. -/
@[inline] def idx (n : ℕ) (p : Pt) : ℕ := (p.x * n + p.y) * n + p.z

@[inline] def decode (n i : ℕ) : Pt := ⟨i / (n*n), i / n % n, i % n⟩

/-- The generator uses a gcd step, with positive and negative components
stored separately. Each emitted bit is checked by the real-line test.
For safety only soundness of the mask is needed. -/
@[inline] def rayBit (n : ℕ) (p q r : Pt) : ℕ :=
  if aligned p q r then 1 <<< idx n r else 0

def rayWalk (n : ℕ) (p q up dn : Pt) : ℕ → Pt → ℕ
  | 0, _ => 0
  | k+1, a =>
    let x := a.x + up.x
    let y := a.y + up.y
    let z := a.z + up.z
    if dn.x ≤ x ∧ x - dn.x < n ∧ dn.y ≤ y ∧ y - dn.y < n ∧ dn.z ≤ z ∧ z - dn.z < n then
      let r : Pt := ⟨x - dn.x, y - dn.y, z - dn.z⟩
      rayBit n p q r ||| rayWalk n p q up dn k r
    else 0

/-- All other grid cells on the line through cells i and j. -/
def ray (n i j : ℕ) : ℕ :=
  let p := decode n i
  let q := decode n j
  let a := q.x - p.x
  let b := q.y - p.y
  let c := q.z - p.z
  let u := p.x - q.x
  let v := p.y - q.y
  let w := p.z - q.z
  let d := Nat.gcd (a + u) (Nat.gcd (b + v) (c + w))
  if d = 0 then 0 else
    let up : Pt := ⟨a/d, b/d, c/d⟩
    let dn : Pt := ⟨u/d, v/d, w/d⟩
    rayWalk n p q up dn n (if d = 1 then q else p) ||| rayWalk n p q dn up n p

end ElasticCube

/-! Source file Plane.lean -/

namespace ElasticCube

@[inline] def rowAxis : Axis → Axis
  | .X => .Y
  | .Y => .X
  | .Z => .X

@[inline] def colAxis : Axis → Axis
  | .X => .Z
  | .Y => .Z
  | .Z => .Y

@[inline] def slot (n : ℕ) (a : Axis) (p : Pt) : ℕ :=
  coord (rowAxis a) p * n + coord (colAxis a) p

@[inline] def embed (n : ℕ) (a : Axis) (i k : ℕ) : Pt :=
  match a with
  | .X => ⟨i, k / n, k % n⟩
  | .Y => ⟨k / n, i, k % n⟩
  | .Z => ⟨k / n, k % n, i⟩

end ElasticCube

/-! Source file Mask.lean -/

namespace ElasticCube

/-- The bit mask of a list of lattice indices. -/
def bits : List ℕ → ℕ
  | [] => 0
  | i::is => (1 <<< i) ||| bits is

/-- Remove all bits of b from a. -/
@[inline] def cut (a b : ℕ) := a ^^^ (a &&& b)

/-- The union of forbidden indices arising from the pairs (p,q), q in L. -/
def shadow (ban : ℕ → ℕ → ℕ) (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | q::qs => ban p q ||| shadow ban p qs

end ElasticCube

/-! Source file Global.lean -/

namespace ElasticCube

def rayTable (n : ℕ) : Array (Array ℕ) :=
  Array.ofFn fun i : Fin (n*n*n) =>
    Array.ofFn fun j : Fin (n*n*n) => ray n i.val j.val

@[noinline] def readRays (t : Array (Array ℕ)) (i j : ℕ) : ℕ :=
  (t.getD i #[]).getD j 0

/-- Build the table once and partially apply the read operation. -/
@[macro_inline] def mkRays (n : ℕ) : ℕ → ℕ → ℕ := readRays (rayTable n)

/-- Re-encode a list of local slots as global indices. -/
def cast (n : ℕ) (a : Axis) (i : ℕ) (b : List ℕ) : List ℕ :=
  b.map fun k => idx n (embed n a i k)

/-- Ban any third site on a line from b to c. Taking b = c includes
all internal pairs. Equal endpoints contribute no forbidden site. -/
def cross (ban : ℕ → ℕ → ℕ) : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | p::ps, qs => shadow ban p qs ||| cross ban ps qs

def gather (n : ℕ) (a : Axis) (i bad : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 =>
    let atSite := bad.testBit (idx n (embed n a i m))
    gather n a i bad m ||| (if atSite then 0 else 1 <<< m)

/-- Extract all available slots and the distinct forced slots of a plane.
An X section occupies a contiguous block in the global mask. -/
def mkLayer (n : ℕ) (a : Axis) (i : ℕ) (forced : List ℕ) (bad : ℕ) : ℕ × List ℕ :=
  let avail := match a with
    | .X => cut (2^(n*n) - 1) (bad >>> (i*n*n))
    | .Y => gather n .Y i bad (n*n)
    | .Z => gather n .Z i bad (n*n)
  let req := forced.filterMap fun u =>
    let p := decode n u
    if coord a p = i then some (slot n a p) else none
  (avail, req.eraseDups)

end ElasticCube

/-! Source file Full.lean -/

namespace ElasticCube

def fullIndex (n : ℕ) (ws : List ℕ) : Array (Array (List ℕ)) :=
  Array.ofFn fun i : Fin (n*n) =>
    let ys := ws.filter (fun w => w.testBit i.val)
    Array.ofFn fun j : Fin (n*n) =>
      ys.filter (fun w => w.testBit j.val)

@[inline] def candidates (T : Array (Array (List ℕ))) (x y : ℕ) : List ℕ :=
  (T.getD x #[]).getD y []

def fitsFull (a : ℕ) (ps : List ℕ) : List ℕ → Bool
  | [] => false
  | w::ws =>
    (ps.all (fun x => w.testBit x) && (w &&& a) == w) || fitsFull a ps ws

@[noinline] def testFull (ws : List ℕ) (T : Array (Array (List ℕ)))
    (a : ℕ) (ps : List ℕ) : Bool :=
  match ps with
  | x::y::rest => fitsFull a rest (candidates T x y)
  | _ => fitsFull a ps ws

/-- Partially apply this operation to share the full-board index across all queries. -/
@[macro_inline] def mayFull (n : ℕ) (B : List (List ℕ)) : ℕ → List ℕ → Bool :=
  let ws := B.map bits
  testFull ws (fullIndex n ws)

end ElasticCube

/-! Source file Near.lean -/

namespace ElasticCube

def stripes (n : ℕ) (f : ℕ → ℕ) : List ℕ :=
  (List.range n).map fun r =>
    bits ((List.range (n*n)).filter (fun x => decide (f x = r)))

@[inline] def bit1 (x : ℕ) := 1 <<< x

@[inline] def cap (w : ℕ) : ℕ :=
  if w == 0 then 0 else if w == bit1 w.log2 then 1 else 2

def room (a : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | m::ms, d =>
    let loss := 2 - cap (a &&& m)
    if d < loss then false else room a ms (d-loss)

abbrev PairMask := ℕ × ℕ
@[inline] def lo (a : ℕ) := a &&& (2^62-1)
@[inline] def hi (a : ℕ) := a >>> 62
def splitStripe (a : ℕ) : PairMask := (lo a, hi a)

@[inline] def capStep (w : ℕ) : ℕ :=
  if w == 0 then 0 else if w &&& (w-1) == 0 then 1 else 2

@[inline] def pairLoss (x y : ℕ) : ℕ :=
  if x == 0 then 2 - capStep y else if y == 0 then 2 - capStep x else 0

def roomF (a b : ℕ) : List PairMask → ℕ → Bool
  | [], _ => true
  | m::ms, d =>
    let loss := pairLoss (a &&& m.1) (b &&& m.2)
    if d < loss then false else roomF a b ms (d-loss)

@[inline] def popStep (x : ℕ) := x &&& (x-1)
def weight : ℕ → ℕ → Nat
  | 0, _ => 0
  | t+1, w => if w == 0 then 0 else 1 + weight t (popStep w)

def chooseLineF (a b : ℕ) : List PairMask → ℕ → ℕ → Nat
  | [], _, best => best
  | m::ms, cost, best =>
    let x := a &&& m.1
    let y := b &&& m.2
    if x == 0 && y == 0 then chooseLineF a b ms cost best else
    let c := weight cost x
    let n := c + weight (cost-c) y
    if n < cost then
      let v := if x == 0 then 62 + y.log2 else x.log2
      if n == 1 then v else chooseLineF a b ms n v
    else chooseLineF a b ms cost best

abbrev BanFn := ℕ → ℕ → Nat

def search (rows cols both : List PairMask) (ban : BanFn) :
    ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | t+1, a, ps, used =>
    let x := lo a
    let y := hi a
    if roomF x y rows 1 && roomF x y cols 1 then
      let live := cut a used
      if live == 0 then true else
      let v := chooseLineF (lo live) (hi live) both 12 live.log2
      let e := bit1 v
      search rows cols both ban t (cut a (shadow ban v ps)) (v::ps) (used ||| e) ||
        search rows cols both ban t (cut a e) ps used
    else false

@[macro_inline] def near (n : ℕ) (ban : BanFn) : ℕ → List ℕ → Bool :=
  let r := (stripes n (· / n)).map splitStripe
  let c := (stripes n (· % n)).map splitStripe
  searchWrap r c (r++c)
where
  searchWrap (r c rc : List PairMask) (a : ℕ) (ps : List ℕ) :=
    search r c rc ban (n*n+1) a ps (bits ps)

end ElasticCube

/-! Source file Score.lean -/

namespace ElasticCube

structure Probe where
  layer : ℕ
  available : ℕ
  fixed : List ℕ
  cost : ℕ
  base : ℕ

abbrev Fit := ℕ → List ℕ → Bool

def inspect (n : ℕ) (fit : Fit) (ax : Axis) (forced : List ℕ) (bad i : ℕ) : Probe :=
  let l := mkLayer n ax i forced bad
  if fit l.1 l.2 then ⟨i,l.1,l.2,n*n+1,0⟩
  else ⟨i,l.1,l.2,weight (n*n) l.1,1⟩

@[inline] def extra (test : Fit) (p : Probe) : ℕ :=
  if p.base == 0 || test p.available p.fixed then 0 else 1

def enough (test : Fit) : List Probe → ℕ → Bool
  | [], d => d == 0
  | p::ps, d => if d == 0 then true else enough test ps (d - extra test p)

def checkAxis (n : ℕ) (fit test : Fit) (forced : List ℕ) (bad : ℕ) (ax : Axis) : Bool :=
  let l := (List.range n).map (inspect n fit ax forced bad)
  let deficit := n - (l.map Probe.base).sum
  enough test (l.mergeSort (fun p q => decide (p.cost ≤ q.cost))) deficit

end ElasticCube

/-! Source file Join.lean -/

namespace ElasticCube

abbrev JoinReject := ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool

structure MarkedBoard where
  slots : List ℕ
  rows : ℕ
  cols : ℕ

/-- Pack row-major or transposed row-major positions into a natural number. -/
def pack (f : ℕ → ℕ) (xs : List ℕ) : ℕ :=
  xs.foldr (fun x w => w ||| (1 <<< f x)) 0

@[inline] def transposeSlot (n u : ℕ) : ℕ := u % n * n + u / n

def markBoard (n : ℕ) (xs : List ℕ) : MarkedBoard :=
  ⟨xs, pack id xs, pack (transposeSlot n) xs⟩

@[inline] def lineKey (n r w : ℕ) : ℕ :=
  (w >>> (r*n)) &&& ((1 <<< n)-1)

abbrev BoardIndex (α : Type) [BEq α] [Hashable α] :=
  Std.HashMap α (List MarkedBoard)

def boardIndex {α : Type} [BEq α] [Hashable α]
    (key : MarkedBoard → α) (B : List MarkedBoard) : BoardIndex α :=
  B.foldl (fun M b =>
    let k := key b
    M.insert k (b :: M.getD k [])) (Std.HashMap.emptyWithCapacity B.length)

@[inline] def yKey (n i : ℕ) (y : MarkedBoard) : ℕ := lineKey n i y.rows

@[inline] def zKey (n i j : ℕ) (z : MarkedBoard) : ℕ × ℕ :=
  (lineKey n i z.rows, lineKey n j z.cols)

def checkX (n : ℕ) (reject : JoinReject) (i j k : ℕ)
    (Y : BoardIndex ℕ) (Z : BoardIndex (ℕ × ℕ)) (x : MarkedBoard) : Bool :=
  let cx := lineKey n k x.cols
  let checkY := reject i j k x.slots
  (Y.getD (lineKey n j x.rows) []).all fun y =>
    let checkZ := checkY y.slots
    (Z.getD (cx, lineKey n k y.cols) []).all fun z => checkZ z.slots

/-- One height triple and a tranche of X-boards. Y and Z use the entire catalog. -/
def joinShard (n : ℕ) (B : List (List ℕ)) (reject : JoinReject) (i j k : ℕ)
    (Xs : List (List ℕ)) : Bool :=
  let M := B.map (markBoard n)
  let Y := boardIndex (yKey n i) M
  let Z := boardIndex (zKey n i j) M
  (Xs.map (markBoard n)).all (checkX n reject i j k Y Z)

/-- A complete check at one height triple. -/
def joinAt (n : ℕ) (B : List (List ℕ)) (reject : JoinReject) (i j k : ℕ) : Bool :=
  joinShard n B reject i j k B

/-- Check every normalized height triple. All three directions share a single
marked catalog. The Y index depends only on i and the Z index only on i,j. -/
def joinCheck (n : ℕ) (B : List (List ℕ)) (reject : JoinReject) : Bool :=
  let M := B.map (markBoard n)
  let H := List.range ((n+1)/2)
  H.all fun i =>
    let Y := boardIndex (yKey n i) M
    (H.filter (fun j => decide (i ≤ j))).all fun j =>
      let Z := boardIndex (zKey n i j) M
      (H.filter (fun k => decide (j ≤ k))).all fun k =>
        M.all (checkX n reject i j k Y Z)

end ElasticCube

/-! Source file EnumTest.lean -/

namespace ElasticEnum

/-- Visit the centre row first, alternating the two sides. -/
def row (n r : Nat) : Nat :=
  if r % 2 = 0 then (n-1)/2 - r/2 else (n-1)/2 + (r+1)/2

def slot (n p : Nat) : Nat := row n (p / n) * n + p % n

/-- A selected pair of slots is coded as r*n*n + i*n + j in virtual row order. -/
def left (n a : Nat) : Nat := slot n (a / n)
def right (n a : Nat) : Nat := row n (a / n / n) * n + a % n
def chosen (n : Nat) (l : List Nat) : List Nat :=
  l.flatMap (fun a => [left n a, right n a])

def bits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => bits f i ||| if f i then 2^i else 0

def tab {α : Type} (size : Nat) (f : Nat → α) : Array α :=
  Array.ofFn (fun i : Fin size => f i.val)

def singles (n : Nat) (ban : Nat → Nat → Nat) : Array (Array Nat) :=
  tab (n*n) fun a => tab (n*n) fun b =>
    let bad := ban a b
    bits (fun i => !(bad.testBit (slot n i))) (n*n)

def lookup (T : Array (Array Nat)) (a b : Nat) : Nat :=
  (T.getD a #[]).getD b 0

def pairKeep (n : Nat) (T : Array (Array Nat)) (a b : Nat) : Nat :=
  let u := left n a
  let v := right n a
  let x := left n b
  let y := right n b
  (lookup T u x &&& lookup T u y &&& lookup T v x &&& lookup T v y)
    >>> ((a / n / n + 1)*n)

def pairTable (n : Nat) (ban : Nat → Nat → Nat) : Array (Array Nat) :=
  let T := singles n ban
  tab (n*n*n) fun a => tab (n*n*n) fun b => pairKeep n T a b

def choices (n w : Nat) : List Nat :=
  (List.range n).flatMap fun i =>
    if w.testBit i then
      ((List.range n).filter (fun j => decide (i < j) && w.testBit j)).map (fun j => i*n+j)
    else []

def choicesTable (n : Nat) := tab (2^n) (choices n)

@[inline] def getChoices (C : Array (List Nat)) (rowMask w : Nat) : List Nat :=
  C.getD (w &&& rowMask) []

def viable (n rowMask : Nat) (C : Array (List Nat)) : Nat → Nat → Bool
  | 0, _ => true
  | rem+1, w =>
    !(getChoices C rowMask w).isEmpty && viable n rowMask C rem (w >>> n)

def narrow (c : Array Nat) : List Nat → Nat → Nat
  | [], w => w
  | p::ps, w => narrow c ps (w &&& c.getD p 0)

def explore (n rowMask : Nat) (C : Array (List Nat)) (T : Array (Array Nat)) :
    Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, _, _, prev => [chosen n prev]
  | fuel+1, r, w, prev =>
    let suffix := w >>> n
    let base := r*n*n
    (getChoices C rowMask w).flatMap fun ij =>
      let a := base + ij
      let z := narrow (T.getD a #[]) prev suffix
      if viable n rowMask C fuel z then
        explore n rowMask C T fuel (r+1) z (a::prev)
      else []

def boards (n : Nat) (ban : Nat → Nat → Nat) : List (List Nat) :=
  explore n (2^n-1) (choicesTable n) (pairTable n ban) n 0 (2^(n*n)-1) []
end ElasticEnum

/-! Source file EndCheck.lean -/

namespace ElasticCube

def catalog (n : ℕ) := ElasticEnum.boards n (ray n)

/-- The row lookup is shared by every second endpoint. -/
def castRow (row : Array ℕ) : List ℕ → ℕ
  | [] => 0
  | j::js => row.getD j 0 ||| castRow row js

def castPairs (t : Array (Array ℕ)) : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | i::is, js => castRow (t.getD i #[]) js ||| castPairs t is js

def rejectTriple (n : ℕ) (t : Array (Array ℕ)) (fit test : Fit) : JoinReject :=
  fun i j k x y z =>
    let X := cast n .X i x
    let Y := cast n .Y j y
    let Z := cast n .Z k z
    let xy := castPairs t X Y
    if Z.any (fun u => xy.testBit u) then true
    else
      let forced := X ++ Y ++ Z
      let bad := xy ||| castPairs t X Z ||| castPairs t Y Z |||
        castPairs t X X ||| castPairs t Y Y ||| castPairs t Z Z
      checkAxis n fit test forced bad .X ||
      checkAxis n fit test forced bad .Y ||
      checkAxis n fit test forced bad .Z

def heights (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  let H := List.range ((n+1)/2)
  H.flatMap fun i => H.flatMap fun j =>
    ((H.filter fun k => decide (i ≤ j ∧ j ≤ k))).map fun k => (i,j,k)

def pieces (B : List (List ℕ)) : List (List (List ℕ)) :=
  (List.range 12).map fun s => B.filter fun x => (hash x).toNat % 12 == s

def runAll (n : ℕ) (B : List (List ℕ)) (r : JoinReject) : Bool :=
  let chunks := pieces B
  let jobs := (heights n).flatMap fun u =>
    chunks.map fun xs => Task.spawn fun _ => joinShard n B r u.1 u.2.1 u.2.2 xs
  jobs.all Task.get

/-- The only input is the side length. No externally supplied catalog or
triple counts enter the decision. -/
def verifyCube (n : ℕ) : Bool :=
  let B := catalog n
  let t := rayTable n
  let ban := readRays t
  let fit := mayFull n B
  let test := near n ban
  runAll n B (rejectTriple n t fit test)


end ElasticCube
