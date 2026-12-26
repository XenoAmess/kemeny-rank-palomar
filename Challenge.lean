module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
noncomputable section BoundsSource
namespace Kemeny.Bounds
/-- Nonnegative integral data for one scaled quadratic matrix and a simplex certificate. -/
structure Row where
  tag : Nat
  b : List Nat
  h : List (List Nat)
  denom : Nat
  p : List Nat
  c : Nat
  t : Nat
/-- Integer dot product with paired list positions. -/
def dot (x y : List Nat) : Nat := (List.zipWith (· * ·) x y).sum
/-- Five special coefficient pairs or the general exclusion inequalities. -/
def top (tag c t D : Nat) : Bool :=
  if tag == 1000112132234354455 then 12*c == 79*D && 6*t == 107*D
  else if tag == 10001121422333444 then 81*c == 533*D && 6*t == 97*D
  else if tag == 1000112122334354455 then 81*c == 533*D && 3*t == 56*D
  else if tag == 100021113222333 then 2*c == 13*D && t == 12*D
  else if tag == 10004111422243334 then 2*c == 13*D && t == 14*D
  else 2*c <= 13*D && 32*c <= 179*D + 2*t
/-- The exact winning mark at eighteen and inequalities for the other marks. -/
def bottom (tag i den a v slope : Nat) : Bool :=
  if tag == 1010102122334354545 && i == 4 then
    15*v == 17038*den && 5*slope == 512*den && a == 2*den
  else
    15*v > 17038*den && 5*slope >= 512*den && a >= 2*den
/-- Support, dimensions, leading terms and marked-edge tests. -/
def check (r : Row) : Bool :=
  let n := r.b.length
  let den := r.denom
  let D := den*r.p.sum
  let d := 18-r.b.sum
  let hp := r.h.map (fun row => dot row r.p)
  let hb := r.h.map (fun row => dot row r.b)
  let bb := dot hb r.b
  D > 0 && r.b.sum <= 18 && r.p.length == n && r.h.length == n &&
    r.h.all (fun row => row.length == n) &&
    hp.all (fun v => v <= r.c) && dot hp r.p == r.c*r.p.sum &&
    r.t + 2*dot hp r.b == 2*r.c*r.b.sum && top r.tag r.c r.t D &&
    (List.range n).all fun i =>
      let a := (r.h[i]?.getD [])[i]?.getD 0
      let u := hb[i]?.getD 0
      bottom r.tag i den a (bb+2*d*u+d*d*a) (2*(u+d*a))
end Kemeny.Bounds
end BoundsSource
noncomputable section InverseSource
namespace Kemeny.Bounds
/-- Tails in dart order and a shifted integral fundamental matrix. -/
structure Witness where
  tails : List Nat
  scale : Nat
  shift : Nat
  M : List (List Nat)
/-- A matrix lookup. Dimensions are checked separately. -/
def entry (m : List (List Nat)) (i j : Nat) := (m[i]?.getD [])[j]?.getD 0
/-- Consecutive pairs represent opposite darts. -/
def rev (i : Nat) := if i % 2 == 0 then i+1 else i-1
/-- Scaled inverse identities, lower bounds and edge coefficient reconstruction. -/
def checkMatrix (r : Row) (w : Witness) : Bool :=
  let q := w.tails.length
  let D := w.scale
  let ids := List.range q
  let es := List.range r.b.length
  let v := fun i => w.tails[i]?.getD 0
  let f := entry w.M
  let pair := fun i j => f (2*i) (2*j) + f (2*i) (2*j+1) +
    f (2*i+1) (2*j) + f (2*i+1) (2*j+1)
  let diag := fun i => f (2*i) (2*i) + f (2*i+1) (2*i+1)
  D > 0 && q == 2*r.b.length && q > 0 &&
    w.M.length == q && w.M.all (fun a => a.length == q) &&
    w.tails.foldl (fun acc digit => 10*acc+digit) 1 == r.tag &&
    w.tails.all (· < 10) &&
    ids.all (fun i =>
      let succ := ids.filter fun j => v j == v (rev i) && j != rev i
      let n := succ.length
      n >= 2 && ids.all fun j =>
        q*n*f i j + n*D ==
          q*(succ.map (fun k => f k j)).sum + (if i == j then q*n*D else 0)) &&
    ids.all (fun j => (ids.map fun i => f i j).sum == D+q*w.shift) &&
    es.all fun i =>
      let a := v (2*i)
      let b := v (2*i+1)
      let repeated := (List.range i).any fun j => v (2*j) == a && v (2*j+1) == b
      a <= b && (r.b[i]?.getD 0) == (if a == b then 3 else if repeated then 2 else 1) &&
        es.all fun j =>
          2*D*entry r.h i j + r.denom*(pair i j + pair j i) ==
          2*r.denom*(diag i + diag j + (if i == j then D else 0))
end Kemeny.Bounds
end InverseSource
noncomputable section EnergySource
namespace Kemeny
/-- An undirected multigraph given by tails and a fixed-point-free reversal of darts. -/
structure DartGraph (D V : Type*) where
  tail : D → V
  rev : Equiv.Perm D
  invol : Function.Involutive rev
  fixedFree : ∀ i, rev i ≠ i
namespace DartGraph
variable {D V : Type*} [Fintype D] [DecidableEq V] (G : DartGraph D V)
/-- The darts starting at a vertex. -/
def outgoing (v : V) : Finset D := Finset.univ.filter fun i => G.tail i = v
/-- The number of outgoing darts, counting each loop twice. -/
def degree (v : V) : ℕ := (G.outgoing v).card
/-- Every incident vertex has degree at least three. -/
def MinThree : Prop := ∀ i, 3 ≤ G.degree (G.tail i)
/-- The arithmetic mean on one outgoing fiber. -/
def mean (u : D → ℝ) (v : V) : ℝ :=
  (∑ i ∈ G.outgoing v, u i) / (G.degree v : ℝ)
/-- A dart deviation from its fiber mean scaled by degree over degree minus one. -/
def jump (u : D → ℝ) (i : D) : ℝ :=
  (G.degree (G.tail i) : ℝ) / ((G.degree (G.tail i) : ℝ) - 1) *
    (u i - G.mean u (G.tail i))
/-- The local weight one minus twice the reciprocal degree. -/
def weight (i : D) : ℝ :=
  ((G.degree (G.tail i) : ℝ) - 2) / (G.degree (G.tail i) : ℝ)
variable [DecidableEq D]
/-- The uniform mean over legal nonbacktracking continuations. -/
def transition (u : D → ℝ) (i : D) : ℝ :=
  (∑ j ∈ (G.outgoing (G.tail (G.rev i))).erase (G.rev i), u j) /
    ((G.degree (G.tail (G.rev i)) : ℝ) - 1)
variable {u z : D → ℝ}
end DartGraph
end Kemeny
end EnergySource
noncomputable section FirstHitSource
namespace Kemeny.FirstHit
/-- A positive linear transition operator preserving constants. -/
structure Chain (S : Type*) where
  step : (S → ℝ) → S → ℝ
  const (a : ℝ) (s : S) : step (fun _ => a) s = a
  mono {f g : S → ℝ} (h : ∀ s, f s ≤ g s) (s : S) : step f s ≤ step g s
  add (f g : S → ℝ) (s : S) : step (fun r => f r + g r) s = step f s + step g s
  scale (a : ℝ) (f : S → ℝ) (s : S) : step (fun r => a * f r) s = a * step f s
namespace Chain
variable {S : Type*} [DecidableEq S] (C : Chain S) (t : S)
/-- The probability that the first hit occurs after step n. -/
def survival : ℕ → S → ℝ
  | 0, s => if s = t then 0 else 1
  | n + 1, s => if s = t then 0 else C.step (survival n) s
/-- The sum of the first n survival probabilities. -/
def trunc (n : ℕ) (s : S) : ℝ := ∑ k ∈ Finset.range n, C.survival t k s
/-- The least upper bound of the truncated mean hitting times. -/
def meanHit (s : S) : ℝ := sSup (Set.range fun n => C.trunc t n s)
/-- The probability of a first hit at the specified time, including time zero. -/
def first : ℕ → S → ℝ
  | 0, s => if s = t then 1 else 0
  | n + 1, s => if s = t then 0 else C.step (first n) s
/-- The killed first-step equations with zero boundary value at the target. -/
def Solves (h : S → ℝ) : Prop :=
  h t = 0 ∧ ∀ s, s ≠ t → h s = 1 + C.step h s
variable [Fintype S] {C t} {h : S → ℝ}
end Chain
variable {D : Type*} [Fintype D]
/-- Matrix action on a column vector. -/
def act (A : D → D → ℝ) (f : D → ℝ) (i : D) : ℝ := ∑ k, A i k * f k
/-- A doubly stochastic transition matrix with positive integral holding lengths. -/
structure Expansion (D : Type*) [Fintype D] where
  P : D → D → ℝ
  x : D → ℕ
  pos (i : D) : 0 < x i
  nonneg (i k : D) : 0 ≤ P i k
  row (i : D) : ∑ k, P i k = 1
  col (k : D) : ∑ i, P i k = 1
namespace Expansion
variable (E : Expansion D)
/-- The total number of expanded states as a real number. -/
def total : ℝ := ∑ i, (E.x i : ℝ)
/-- A base dart with a position strictly below its length. -/
abbrev State := Σ i, Fin (E.x i)
/-- Position zero on a segment. -/
def start (i : D) : E.State := ⟨i, 0, E.pos i⟩
theorem act_const (a : ℝ) (i : D) : act E.P (fun _ => a) i = a := by sorry
/-- Advance along the segment or use the base matrix at its end. -/
def forward (f : E.State → ℝ) (s : E.State) : ℝ :=
  if h : s.2.val + 1 < E.x s.1 then f ⟨s.1, s.2.val + 1, h⟩
  else act E.P (fun i => f (E.start i)) s.1
/-- The stochastic operator of the expanded walk. -/
def chain : Chain E.State where
  step := E.forward
  const a s := by unfold forward; split; rfl; exact E.act_const a _
  mono {f g} h s := by
    unfold forward
    split
    · exact h _
    · exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h _) (E.nonneg _ _)
  add f g s := by
    unfold forward
    split
    · rfl
    · simp only [act, mul_add, Finset.sum_add_distrib]
  scale a f s := by
    unfold forward
    split
    · rfl
    · unfold act
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
/-- A right inverse of the identity minus transition plus the uniform projection. -/
def Fundamental (F : D → D → ℝ) : Prop :=
  ∀ v i, act F v i - act E.P (act F v) i +
    (∑ k, act F v k) / (Fintype.card D : ℝ) = v i
/-- The inverse equation restricted to zero-sum loads. -/
def Poisson (F : D → D → ℝ) : Prop :=
  ∀ v, ∑ i, v i = 0 → ∀ i, act F v i - act E.P (act F v) i = v i
variable {E} {F : D → D → ℝ}
variable [DecidableEq D] (E F)
/-- The one-step probabilities on the expanded states. -/
def transition (s r : E.State) : ℝ :=
  if h : s.2.val + 1 < E.x s.1 then
    if (⟨s.1, s.2.val + 1, h⟩ : E.State) = r then 1 else 0
  else if r.2.val = 0 then E.P s.1 r.1 else 0
/-- The vector of lengths centered by a sink at one dart. -/
def charge (j i : D) : ℝ := (E.x i : ℝ) - if i = j then E.total else 0
/-- The difference in Poisson potentials between two segment starts. -/
def headHit (j i : D) : ℝ := act F (E.charge j) i - act F (E.charge j) j
variable {E F}
variable (E F)
/-- The start-to-start potential corrected for both positions and a missed target. -/
def value (t s : E.State) : ℝ :=
  E.headHit F t.1 s.1 + t.2.val - s.2.val +
    if s.1 = t.1 ∧ t.2.val < s.2.val then E.total else 0
variable {E F}
variable (E F)
/-- Mean time to a uniformly chosen target from the given start. -/
def kemeny (s : E.State) : ℝ := (∑ t, E.chain.meanHit t s) / E.total
/-- The directed-length quadratic with the half-square correction. -/
def quadratic (F : D → D → ℝ) : ℝ :=
  E.total * (∑ j, F j j * E.x j) - (∑ i, ∑ j, (E.x i : ℝ) * F i j * E.x j) +
    (1 / 2) * ∑ j, (E.x j : ℝ) ^ 2
variable {E F}
end Expansion
end Kemeny.FirstHit
end FirstHitSource
noncomputable section KernelSource
namespace Kemeny
open FirstHit
namespace FirstHit
variable {D : Type*} [DecidableEq D]
variable [Fintype D]
namespace Expansion
variable (E : Expansion D)
/-- Identity minus base transition plus projection onto constants. -/
def centered (u : D → ℝ) (i : D) : ℝ :=
  u i - act E.P u i + (∑ j, u j) / (Fintype.card D : ℝ)
end Expansion
end FirstHit
namespace DartGraph
variable {D V : Type*} [Fintype D] [DecidableEq D] [DecidableEq V] (G : DartGraph D V)
/-- Reachability between any two tails via ordinary unoriented paths. -/
def Connected : Prop :=
  ∀ i j, Relation.ReflTransGen
    (fun v w => ∃ k, G.tail k = v ∧ G.tail (G.rev k) = w) (G.tail i) (G.tail j)
/-- The nonbacktracking transition probability on core darts. -/
def kernel (i j : D) : ℝ :=
  if j ∈ (G.outgoing (G.tail (G.rev i))).erase (G.rev i) then
    1 / ((G.degree (G.tail (G.rev i)) : ℝ) - 1)
  else 0
theorem kernel_nonneg (hd : G.MinThree) (i j : D) : 0 ≤ G.kernel i j := by sorry
theorem kernel_row (hd : G.MinThree) (i : D) : ∑ j, G.kernel i j = 1 := by sorry
theorem kernel_col (hd : G.MinThree) (j : D) : ∑ i, G.kernel i j = 1 := by sorry
/-- The core walk expanded with the specified positive lengths. -/
def expansion (hd : G.MinThree) (x : D → ℕ) (hx : ∀ i, 0 < x i) : Expansion D where
  P := G.kernel
  x := x
  pos := hx
  nonneg := G.kernel_nonneg hd
  row := G.kernel_row hd
  col := G.kernel_col hd
theorem fundamental_exists (hd : G.MinThree) (hconn : G.Connected) (x : D → ℕ) (hx : ∀ i, 0 < x i) : ∃ F, (G.expansion hd x hx).Fundamental F := by sorry
/-- A chosen fundamental inverse, independent of length. -/
def fundamental (hd : G.MinThree) (hconn : G.Connected) : D → D → ℝ :=
  Classical.choose (G.fundamental_exists hd hconn (fun _ => 1) (fun _ => Nat.one_pos))
end DartGraph
end Kemeny
end KernelSource
noncomputable section StrandSource
namespace Kemeny.Strand
open DartGraph
variable {D V : Type*} [Fintype D] [DecidableEq V] {G : DartGraph D V}
/-- The tail of this dart has degree at least three. -/
def branch (G : DartGraph D V) (a : D) := 3 ≤ G.degree (G.tail a)
/-- A permitted continuation through a vertex of degree two. -/
def step (G : DartGraph D V) (a b : D) :=
  G.tail (G.rev a) = G.tail b ∧ G.degree (G.tail b) = 2 ∧ G.rev a ≠ b
/-- A strand prefix indexed by the number of continuations. -/
inductive Path (G : DartGraph D V) (a : D) : ℕ → D → Prop
  | nil : Path G a 0 a
  | snoc {n b c} : Path G a n b → step G b c → Path G a (n+1) c
namespace Path
variable {a b c e : D} {n m : ℕ}
theorem no_flip (p : Path G a n b) : b ≠ G.rev a := by sorry
end Path
variable {a b c : D} {n : ℕ}
/-- Every vertex has degree at least two. -/
def MinTwo (G : DartGraph D V) := ∀ v, 2 ≤ G.degree v
theorem prolong (hd : MinTwo G) (ha : branch G a) (p : Path G a n b) : ∃ l c, Path G b l c ∧ branch G (G.rev c) := by sorry
/-- Some branch dart leads to the given dart along a strand. -/
def reached (G : DartGraph D V) (d : D) := ∃ a n, branch G a ∧ Path G a n d
end Kemeny.Strand
end StrandSource
noncomputable section CompressSource
namespace Kemeny.Strand
open DartGraph
variable {D V : Type*} [Fintype D] [DecidableEq V] {G : DartGraph D V}
/-- Darts leaving the branch vertices. -/
abbrev Start (G : DartGraph D V) :=
  {a // branch G a}
instance (G : DartGraph D V) : DecidablePred (branch G) :=
  fun a => inferInstanceAs (Decidable (3 ≤ G.degree (G.tail a)))
variable (hd : MinTwo G)
/-- Number of internal vertices before the next branch. -/
def depth (a : Start G) := (prolong hd a.prop Path.nil).choose
/-- The last directed edge before reaching a branch. -/
def last (a : Start G) := (prolong hd a.prop Path.nil).choose_spec.choose
theorem ends (a : Start G) : Path G a.val (depth hd a) (last hd a) ∧ branch G (G.rev (last hd a)) := by sorry
/-- Initial dart for the opposite orientation of a strand. -/
def back (a : Start G) : Start G := ⟨_,(ends hd a).2⟩
theorem back_invol : Function.Involutive (back hd) := by sorry
/-- Compressed graph with the original vertex labels. -/
def core : DartGraph (Start G) V where
  tail a := G.tail a.val
  rev := ⟨back hd,back hd,back_invol hd,back_invol hd⟩
  invol := back_invol hd
  fixedFree a h := by
    have he : G.rev (last hd a) = a.val := congrArg Subtype.val h
    exact (ends hd a).1.no_flip (by rw [← he,G.invol])
/-- The set of branch vertices. -/
def vertices [Fintype V] (G : DartGraph D V) := Finset.univ.filter (fun v => 3 ≤ G.degree v)
end Kemeny.Strand
end CompressSource
noncomputable section LegalStrandSource
namespace Kemeny.Strand
variable {D V : Type*} [Fintype D] [DecidableEq V] {G : DartGraph D V}
/-- No loops and at most one dart per ordered pair of endpoints. -/
def Simple (C : DartGraph D V) :=
  (∀ i, C.tail i ≠ C.tail (C.rev i)) ∧
  ∀ i j, C.tail i = C.tail j → C.tail (C.rev i) = C.tail (C.rev j) → i = j
/-- A loop has depth at least two. At most one parallel edge has depth zero. -/
def Legal (C : DartGraph D V) (l : D → ℕ) :=
  (∀ a, C.tail a = C.tail (C.rev a) → 2 ≤ l a) ∧
  ∀ a b, C.tail a = C.tail b → C.tail (C.rev a) = C.tail (C.rev b) →
    l a = 0 → l b = 0 → a = b
variable (hd : MinTwo G)
variable {i j : D}
end Kemeny.Strand
end LegalStrandSource
noncomputable section StrandIsoSource
namespace Kemeny.Strand
/-- A dart bijection preserving reversal and the tail partition. -/
structure Iso {D V F W : Type*} (G : DartGraph D V) (H : DartGraph F W) where
  toDart : D ≃ F
  rev : ∀ d, toDart (G.rev d) = H.rev (toDart d)
  tails : ∀ i j, G.tail i = G.tail j ↔ H.tail (toDart i) = H.tail (toDart j)
end Kemeny.Strand
end StrandIsoSource
noncomputable section OffsetsSource
namespace Kemeny.Offsets
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
variable {ι : Type*} [Fintype ι]
section Quadratic
variable {K : Type*} [Field K] [LinearOrder K]
/-- The unweighted coordinate pairing. -/
def dot (x y : ι → K) : K := ∑ i, x i * y i
/-- Matrix times a column. -/
def action (H : ι → ι → K) (x : ι → K) (i : ι) : K := ∑ j, H i j * x j
/-- The quadratic evaluated on one vector. -/
def form (H : ι → ι → K) (x : ι → K) : K := dot x (action H x)
/-- Twice the difference of the objective and a coordinate of the matrix action. -/
def gap (H : ι → ι → K) (p : ι → K) (i : ι) : K :=
  2 * (form H p - action H p i)
/-- Nonnegative coordinates of sum one. -/
def simplex (x : ι → K) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1
/-- Coordinatewise conversion from integral lengths. -/
def liftInt (l : ι → ℤ) (i : ι) : K := l i
variable {H : ι → ι → K} {p : ι → K}
variable [IsStrictOrderedRing K]
/-- The quadratic leading term minus the linear lower-bound cost. -/
def baseline (H : ι → ι → K) (p : ι → K) (b : ι → ℤ) (m : ℕ) : K :=
  (m : K) ^ 2 * form H p - m * dot (gap H p) (liftInt b)
/-- The integral simplex with coordinate lower bounds. -/
def admissible (b : ι → ℤ) (m : ℕ) (l : ι → ℤ) : Prop :=
  ∑ i, l i = (m : ℤ) ∧ ∀ i, b i ≤ l i
/-- A feasible integer vector with greatest objective. -/
def maximizes (H : ι → ι → K) (b : ι → ℤ) (m : ℕ) (l : ι → ℤ) : Prop :=
  admissible b m l ∧ ∀ l', admissible b m l' → form H (liftInt l') ≤ form H (liftInt l)
end Quadratic
end Kemeny.Offsets
end OffsetsSource
noncomputable section DoublingSource
namespace Kemeny.Doubling
open FirstHit Offsets
variable {ι V : Type*} [Fintype ι]
/-- An edge index with one of two orientations. -/
abbrev Dart (ι : Type*) := ι × Bool
/-- Use the same coordinate on both darts of each edge. -/
def duplicate (x : ι → ℝ) (d : Dart ι) : ℝ := x d.1
variable (F : Dart ι → Dart ι → ℝ)
/-- Sum of the two diagonal terms associated with an edge. -/
def diagonal (i : ι) : ℝ := ∑ a : Bool, F (i, a) (i, a)
/-- Sum of the four entries between two pairs of darts. -/
def block (i j : ι) : ℝ := ∑ a : Bool, ∑ c : Bool, F (i, a) (j, c)
variable [DecidableEq ι]
/-- The length matrix before symmetrization. -/
def raw (i j : ι) : ℝ :=
  2 * diagonal F i - block F i j + if i = j then 1 else 0
/-- The symmetric edge-length matrix. -/
def H (i j : ι) : ℝ := (raw F i j + raw F j i) / 2
variable {F} {E : Expansion (Dart ι)}
variable [DecidableEq V] {G : DartGraph (Dart ι) V}
/-- Agreement of the base expansion with a minimum-degree-three paired dart graph. -/
structure Compatible (G : DartGraph (Dart ι) V) (E : Expansion (Dart ι)) : Prop where
  min_three : G.MinThree
  rev : ∀ d, (G.rev d).1 = d.1
  transition : ∀ u d, G.transition u d = act E.P u d
namespace Compatible
variable (hc : Compatible G E) (hP : E.Poisson F)
include hc hP
end Compatible
section Optimization
variable {b l l' : ι → ℤ} {m : ℕ} (hb : ∀ i, 0 < b i)
/-- The same kernel with positive paired lengths from an admissible integer point. -/
def stretch (E : Expansion (Dart ι)) (hb : ∀ i, 0 < b i) (hl : admissible b m l) :
    Expansion (Dart ι) where
  P := E.P
  x d := (l d.1).toNat
  pos d := Int.pos_iff_toNat_pos.mp ((hb d.1).trans_le (hl.2 d.1))
  nonneg := E.nonneg
  row := E.row
  col := E.col
/-- Maximal target average among all admissible lengths and starting states. -/
def maximizesKemeny (E : Expansion (Dart ι)) (hb : ∀ i, 0 < b i) (m : ℕ) (l : ι → ℤ) : Prop :=
  ∃ hl : admissible b m l, ∀ (s : (stretch E hb hl).State)
    (l' : ι → ℤ) (hl' : admissible b m l') (s' : (stretch E hb hl').State),
    (stretch E hb hl').kemeny s' ≤ (stretch E hb hl).kemeny s
end Optimization
end Kemeny.Doubling
end DoublingSource
noncomputable section CoreCodeSource
namespace Kemeny.CoreCode
open Strand Doubling
variable {V : Type}
/-- A graph whose reversal flips the Boolean orientation. -/
def pairedCore {I : Type} (f : Dart I → V) : DartGraph (Dart I) V where
  tail := f
  rev := Equiv.prodCongr (Equiv.refl _) (⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩ : Bool ≃ Bool)
  invol := by rintro ⟨d,b⟩; cases b <;> rfl
  fixedFree := by rintro ⟨d,b⟩ h; cases b <;> cases h
/-- Finite descriptions using outgoing fibers as vertex names. -/
abbrev Raw (r : ℕ) := Σ k : Fin (3*r+1), Dart (Fin k.val) → Finset (Dart (Fin k.val))
variable {r : ℕ}
/-- The graph of a description. -/
abbrev base (c : Raw r) := pairedCore c.2
/-- A nonempty connected core of the required rank and minimum degree. -/
def valid (c : Raw r) := 0 < c.1.val ∧ (base c).MinThree ∧ (base c).Connected ∧
  (vertices (base c)).card + r = c.1.val + 1
/-- The finite catalogue before forgetting labels. -/
abbrev Code (r : ℕ) := {c : Raw r // valid c}
/-- The edge labels of a core. -/
abbrev Ed (c : Code r) := Fin c.val.1.val
/-- Underlying paired graph. -/
abbrev gr (c : Code r) := base c.val
end Kemeny.CoreCode
end CoreCodeSource
noncomputable section IndexRowSource
namespace Kemeny.Four
open Bounds Doubling CoreCode DartGraph
/-- Edge labels for a row. -/
abbrev E (r : Row) := Fin r.b.length
/-- List entry with a default for out-of-bounds indices. -/
def readAt (l : List ℕ) (i : ℕ) := l[i]?.getD 0
/-- Number each edge twice in opposite orientations. -/
def flat {k : ℕ} (d : Dart (Fin k)) : ℕ := 2*d.1.val + d.2.toNat
/-- Paired graph encoded by the tail array. -/
def model (r : Row) (w : Witness) : DartGraph (Dart (E r)) ℕ :=
  pairedCore (fun d => readAt w.tails (flat d))
variable {r : Row} {w : Witness}
/-- Number of oriented edges. -/
abbrev q (w : Witness) := w.tails.length
/-- Successors as a list of positions. -/
def after (w : Witness) (i : ℕ) := (List.range (q w)).filter fun j =>
  readAt w.tails j == readAt w.tails (Bounds.rev i) && j != Bounds.rev i
/-- The corresponding finite set of outgoing darts. -/
def out (r : Row) (w : Witness) (d : Dart (E r)) :=
  ((model r w).outgoing ((model r w).tail ((model r w).rev d))).erase ((model r w).rev d)
end Kemeny.Four
end IndexRowSource
noncomputable section MatrixProofSource
namespace Kemeny.Four
open Bounds Doubling FirstHit DartGraph
variable {r : Row} {w : Witness}
/-- Shifted and scaled inverse in paired indexing. -/
def rawM (r : Row) (w : Witness) (a b : Dart (E r)) := entry w.M (flat a) (flat b)
/-- Undo the scalar shift and scale. -/
def inverse (r : Row) (w : Witness) (a b : Dart (E r)) : ℝ :=
  ((rawM r w a b : ℝ) - w.shift) / w.scale
variable (h : checkMatrix r w = true)
include h
end Kemeny.Four
end MatrixProofSource
noncomputable section GraphKSource
namespace Kemeny.GraphK
open FirstHit Strand DartGraph
variable {D V A W : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]
  [Fintype A] [DecidableEq A] (G : DartGraph D V)
/-- First-hit survival probability after the specified number of transitions. -/
def avoid (t : D) : ℕ → D → ℝ
  | 0, s => if s = t then 0 else 1
  | n+1, s => if s = t then 0 else act G.kernel (avoid t n) s
/-- Expected first-hit time averaged over a uniform target dart. -/
def value (s : D) : ℝ :=
  (∑ t, sSup (Set.range fun n => ∑ k ∈ Finset.range n, avoid G t k s)) / Fintype.card D
end Kemeny.GraphK
end GraphKSource
noncomputable section RealizeSource
namespace Kemeny.GraphK
open FirstHit Strand DartGraph Doubling Offsets
/-- Global maximum among simple connected graphs of minimum degree two with equal vertex and edge counts. -/
def Best {D V : Type} [Fintype D] [Fintype V] [DecidableEq D] [DecidableEq V]
    (G : DartGraph D V) :=
  ∀ (F W : Type) [Fintype F] [Fintype W] [DecidableEq F] [DecidableEq W]
    (H : DartGraph F W), MinTwo H → H.Connected → Simple H →
    Fintype.card F = Fintype.card D → Fintype.card W = Fintype.card V →
    ∀ i j, value H i ≤ value G j
variable {ι V D W : Type} [Fintype ι] [DecidableEq ι] [DecidableEq V]
  [Fintype D] [DecidableEq D] [DecidableEq W]
  {G : DartGraph D W} {hd : MinTwo G} {C : DartGraph (Dart ι) V}
  (ψ : Iso C (core hd)) (hr : ∀ d, (C.rev d).1 = d.1)
/-- Number of interior vertices on an edge of a given positive length. -/
def dep (l : ι → ℤ) (d : Dart ι) := (l d.1).toNat - 1
/-- Original strand lengths after indexing the core by edge and orientation. -/
def lengths (i : ι) : ℤ := depth hd (ψ.toDart (i,false)) + (1 : ℤ)
variable [Fintype V] [Fintype W] (h3 : C.MinThree) (cc : C.Connected)
variable {b l : ι → ℤ} {m : ℕ} (hb : ∀ i, 0 < b i)
end Kemeny.GraphK
end RealizeSource
noncomputable section OrbitSource
namespace Kemeny.Orbit
section Parallel
variable {E C : Type*} (cls : E → C) (loop : C → Prop)
  (rep : C → E) (hrep : ∀ c, cls (rep c) = c)
  (l : E → ℕ)
/-- The positive length, loop and parallel-edge conditions for simplicity. -/
def legal : Prop :=
  (∀ e, 1 ≤ l e) ∧ (∀ e, loop (cls e) → 3 ≤ l e) ∧
  (∀ i j, cls i = cls j → l i = 1 → l j = 1 → i = j)
/-- The lower bounds after choosing a representative in each parallel class. -/
def normalized : Prop :=
  (∀ e, 1 ≤ l e) ∧ (∀ e, loop (cls e) → 3 ≤ l e) ∧
  (∀ e, e ≠ rep (cls e) → 2 ≤ l e)
end Parallel
end Kemeny.Orbit
end OrbitSource
noncomputable section ProfileSource
namespace Kemeny.Profile
open Strand CoreCode GraphK Doubling Offsets
variable {I V : Type} [DecidableEq V] (f : Dart I → V)
/-- The unordered set of endpoint labels. -/
def endsOf (i : I) : Finset V := {f (i,false), f (i,true)}
/-- Realized endpoint classes. -/
abbrev ClassOf := Set.range (endsOf f)
/-- Parallel class of a given edge. -/
def cls (i : I) : ClassOf f := ⟨_,i,rfl⟩
/-- A single distinct endpoint means a loop. -/
def loopClass (c : ClassOf f) := c.val.card = 1
instance loopDec : DecidablePred (loopClass f) := fun c =>
  inferInstanceAs (Decidable (c.val.card = 1))
/-- A chosen representative of each parallel class. -/
def rep (c : ClassOf f) : I := c.prop.choose
variable [DecidableEq I]
/-- Three on loops, one on designated nonloops, two otherwise. -/
def lower (i : I) : ℤ :=
  if loopClass f (cls f i) then 3 else if i = rep f (cls f i) then 1 else 2
variable {r : ℕ} (c : Code r)
/-- The lower bound function on a code. -/
abbrev bound := lower c.val.2
variable {D W : Type} [Fintype D] [DecidableEq W] {G : DartGraph D W} {hd : MinTwo G}
end Kemeny.Profile
end ProfileSource
noncomputable section RowBoundsSource
namespace Kemeny.RowBounds
open Four Bounds Profile Strand CoreCode Doubling
variable {r : Row} {w : Witness}
/-- Lower bound at a strand index. -/
def B (r : Row) (i : E r) : ℤ := readAt r.b i.val
end Kemeny.RowBounds
end RowBoundsSource
noncomputable section RowIsoSource
namespace Kemeny.RowIso
open Four Bounds CoreCode Strand GraphK Doubling
variable {r s : Row} {u v : Witness}
/-- An isomorphism of paired cores preserving all lengths. -/
def Same (r : Row) (u : Witness) (s : Row) (v : Witness) (x : E r → ℤ) (y : E s → ℤ) :=
  ∃ φ : Iso (model r u) (model s v), ∀ a, x a.1 = y (φ.toDart a).1
end Kemeny.RowIso
end RowIsoSource
noncomputable section SmallSource
namespace Kemeny.Bounds
/-- Ordered distributions of extra length over the baseline. -/
def allocations : List Nat → Nat → List (List Nat)
  | [], n => if n == 0 then [[]] else []
  | a :: tail, n => (List.range (n+1)).flatMap fun i =>
    (allocations tail (n-i)).map fun xs => (a+i)::xs
/-- Numerators and maximizing lengths at edge counts eight through fifteen. -/
def maxima : List (Nat × Nat × Nat × Nat × List (List Nat)) := [
  (8,14569,60,101020312132323,[[1,1,1,1,1,1,2]]),
  (9,4128,13,101020312132333,[[1,1,1,1,1,1,3]]),
  (10,8540,19,10004121314232434,[[3,1,1,1,1,1,1,1]]),
  (11,10629,19,10004121314232434,[[4,1,1,1,1,1,1,1]]),
  (12,12908,19,10004121314232434,[[5,1,1,1,1,1,1,1]]),
  (13,10153,12,10004111423232434,[[3,1,3,1,1,2,1,1]]),
  (14,6991,7,100031113232323,[[3,1,4,1,1,2,2],[4,1,3,1,1,2,2]]),
  (15,1218,1,100031113222333,[[3,1,3,1,3,1,3]])]
/-- Numerators and minimizing marks at edge counts eight through seventeen. -/
def minima : List (Nat × Nat × Nat × Nat × List Nat) := [
  (8,5084,21,10102041314232434,[0,1,2,3,4,5,6,7]),
  (9,7333,24,10102041314232434,[0,1,3,5]),
  (10,15775,42,10102041314232434,[0,1,3,5]),
  (11,75979,168,10102041314232434,[0,1,3,5]),
  (12,11246,21,10102041314232434,[0,1,3,5]),
  (13,59238,95,10102031214243434,[2]),
  (14,749792,1045,10102031214243434,[2]),
  (15,854426,1045,10102031214243434,[2]),
  (16,193104,209,10102031214243434,[2]),
  (17,14477,14,1010102132425343545,[2,3])]
/-- The finite maximum test including the exclusion branch. -/
def shortMax (r : Row) : Bool :=
  let d := r.denom * r.p.sum
  maxima.all fun (m, num, den, tag, xs) =>
    if m < r.b.sum || m*m*r.c*den < num*d + m*r.t*den then tag != r.tag
    else
      let ys := allocations r.b (m-r.b.sum)
      let val := fun y => den * dot y (r.h.map (dot y))
      let goal := num*r.denom
      ys.all (fun y => val y <= goal) &&
        (ys.filter (fun y => val y == goal)) == (if tag == r.tag then xs else [])
/-- The finite minimum test evaluated at marked edges. -/
def shortMin (r : Row) : Bool :=
  let hb := r.h.map (dot r.b)
  let base := dot r.b hb
  let ids := List.range r.b.length
  minima.all fun (m, num, den, tag, idx) =>
    if m < r.b.sum then tag != r.tag
    else
      let x := m - r.b.sum
      let val := fun i => den * (base + 2*x*(hb[i]?.getD 0) +
        x*x*((r.h[i]?.getD [])[i]?.getD 0))
      let goal := num*r.denom
      ids.all (fun i => val i >= goal) &&
        (ids.filter (fun i => val i == goal)) == (if tag == r.tag then idx else [])
end Kemeny.Bounds
end SmallSource
noncomputable section RowSumsSource
namespace Kemeny.Four
open Bounds Doubling
variable {k : ℕ} {x y : List ℕ}
variable {r : Row} {w : Witness}
/-- A list as a real vector indexed by a core edge. -/
def valAt (r : Row) (x : List ℕ) (i : E r) : ℝ := readAt x i.val
/-- Apply the integer matrix to a column. -/
def mulRow (r : Row) (x : List ℕ) := r.h.map fun a => dot a x
/-- The scaled integer numerator. -/
def quad (r : Row) (x : List ℕ) := dot x (mulRow r x)
/-- Scaled matrix as a real array. -/
def nmat (r : Row) (i j : E r) : ℝ := entry r.h i.val j.val
end Kemeny.Four
end RowSumsSource
noncomputable section RowSupportSource
namespace Kemeny.Four
open Bounds Doubling
variable {r : Row} {w : Witness}
/-- The row probability vector. -/
def vec (r : Row) (i : E r) := valAt r r.p i / r.p.sum
/-- Common denominator for the leading coefficients. -/
def den (r : Row) : ℝ := (r.denom : ℝ) * r.p.sum
/-- The edge form associated with the shifted-inverse witness. -/
def table (r : Row) (w : Witness) := H (inverse r w)
variable (h : check r = true) (hw : checkMatrix r w = true)
include h
include hw
variable (hc : (model r w).Connected)
include hc
end Kemeny.Four
end RowSupportSource
noncomputable section SmallProofSource
namespace Kemeny.Four
open Bounds
/-- Lengths satisfying the coordinate bounds in a fixed order. -/
def covers (b x : List ℕ) :=
  x.length = b.length ∧ ∀ i < b.length, readAt b i ≤ readAt x i
variable {r : Row} {w : Witness} {x : List ℕ}
end Kemeny.Four
end SmallProofSource
noncomputable section RowListSource
namespace Kemeny.RowList
open Bounds Four RowBounds Offsets
variable {r : Row} {w : Witness} {m : ℕ} {l : E r → ℤ}
/-- Record lengths in increasing index order. -/
def pack (r : Row) (l : E r → ℤ) : List ℕ := List.ofFn fun i => (l i).toNat
/-- Read a list of natural lengths as integer coordinates. -/
def unpack (r : Row) (x : List ℕ) (i : E r) : ℤ := readAt x i.val
end Kemeny.RowList
end RowListSource
noncomputable section DartPermSource
namespace Kemeny.DartPerm
open Bounds Four RowIso RowList Doubling Strand
variable {r s : Row} {u v : Witness}
/-- Test a bijection of darts for reversal and tail incidence. -/
def valid (t p : List ℕ) : Bool :=
  p.length == t.length && decide p.Nodup &&
    (List.range t.length).all fun i =>
      readAt p i < t.length &&
      readAt p (Bounds.rev i) == Bounds.rev (readAt p i) &&
      (List.range t.length).all fun j =>
        (readAt t i == readAt t j) == (readAt t (readAt p i) == readAt t (readAt p j))
/-- Check equality of lengths after transporting darts. -/
def preserves (t p x y : List ℕ) : Bool :=
  (List.range t.length).all fun i => readAt x (i/2) == readAt y (readAt p i/2)
theorem half (i : Dart (E r)) : flat i / 2 = i.1.val := by sorry
theorem lift_perm (hu : checkMatrix r u = true) (hv : checkMatrix s v = true) (ht : u.tails = v.tails) {p : List ℕ} (h : valid u.tails p = true) : ∃ φ : Iso (model r u) (model s v), ∀ a, flat (φ.toDart a) = readAt p (flat a) := by sorry
theorem identifies (hu : checkMatrix r u = true) (hv : checkMatrix s v = true) (ht : u.tails = v.tails) {p x y : List ℕ} (h : valid u.tails p = true) (he : preserves u.tails p x y = true) : Same r u s v (unpack r x) (unpack s y) := by sorry
end Kemeny.DartPerm
end DartPermSource
noncomputable section BoundPart0Source
namespace Kemeny.Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
/-- The fixed double-tree row. -/
def row000 : Row := ⟨1000112132234354455, [3, 1, 1, 1, 3, 1, 1, 3, 3], [[15, 12, 14, 14, 20, 16, 16, 22, 22], [12, 6, 8, 8, 14, 10, 10, 16, 16], [14, 8, 6, 8, 12, 10, 10, 16, 16], [14, 8, 8, 6, 14, 8, 8, 14, 14], [20, 14, 12, 14, 15, 16, 16, 22, 22], [16, 10, 10, 8, 16, 6, 8, 12, 14], [16, 10, 10, 8, 16, 8, 6, 14, 12], [22, 16, 16, 14, 22, 12, 14, 15, 20], [22, 16, 16, 14, 22, 14, 12, 20, 15]], 3, [1, 0, 0, 0, 1, 0, 0, 1, 1], 79, 214⟩
end Kemeny.Bounds
end BoundPart0Source
noncomputable section BoundPart1Source
namespace Kemeny.Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
/-- The fixed fork row. -/
def row001 : Row := ⟨10001121422333444, [3, 1, 1, 1, 3, 3, 1, 3], [[60, 48, 56, 56, 80, 92, 68, 77], [48, 24, 32, 32, 56, 68, 44, 53], [56, 32, 24, 32, 48, 68, 44, 53], [56, 32, 32, 24, 56, 60, 36, 45], [80, 56, 48, 56, 60, 92, 68, 77], [92, 68, 68, 60, 92, 60, 48, 69], [68, 44, 44, 36, 68, 48, 24, 45], [77, 53, 53, 45, 77, 69, 45, 48]], 12, [8, 0, 0, 0, 8, 11, 0, 0], 2132, 5238⟩
/-- The fixed path row. -/
def row003 : Row := ⟨100021113222333, [3, 1, 3, 1, 3, 1, 3], [[20, 16, 32, 24, 23, 20, 27], [16, 8, 24, 16, 15, 12, 19], [32, 24, 20, 16, 27, 20, 23], [24, 16, 16, 8, 19, 12, 15], [23, 15, 27, 19, 16, 15, 22], [20, 12, 20, 12, 15, 8, 15], [27, 19, 23, 15, 22, 15, 16]], 4, [1, 0, 1, 0, 0, 0, 0], 52, 96⟩
/-- The fixed star row. -/
def row004 : Row := ⟨10004111422243334, [3, 1, 3, 1, 3, 1, 3, 1], [[5, 4, 7, 5, 7, 5, 7, 5], [4, 2, 5, 3, 5, 3, 5, 3], [7, 5, 5, 4, 7, 5, 7, 5], [5, 3, 4, 2, 5, 3, 5, 3], [7, 5, 7, 5, 5, 4, 7, 5], [5, 3, 5, 3, 4, 2, 5, 3], [7, 5, 7, 5, 7, 5, 5, 4], [5, 3, 5, 3, 5, 3, 4, 2]], 1, [1, 0, 1, 0, 1, 0, 1, 0], 26, 56⟩
end Kemeny.Bounds
end BoundPart1Source
noncomputable section RowNamesSource
namespace Kemeny.Roster
open Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
/-- Identifier, ordered list of tails and lower vector. -/
abbrev Label := Nat × List Nat × List Nat
/-- Row labels with the certified normalization. -/
def labels : List Label := [
  (1000112132234354455, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 4, 5, 5], [3, 1, 1, 1, 3, 1, 1, 3, 3]), (10001121422333444, [0, 0, 0, 1, 1, 2, 1, 4, 2, 2, 3, 3, 3, 4, 4, 4], [3, 1, 1, 1, 3, 3, 1, 3]), (1000112122334354455, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 4, 5, 5], [3, 1, 1, 2, 1, 1, 1, 3, 3]),
  (100021113222333, [0, 0, 0, 2, 1, 1, 1, 3, 2, 2, 2, 3, 3, 3], [3, 1, 3, 1, 3, 1, 3]), (10004111422243334, [0, 0, 0, 4, 1, 1, 1, 4, 2, 2, 2, 4, 3, 3, 3, 4], [3, 1, 3, 1, 3, 1, 3, 1]), (10001121224333444, [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 3, 3, 4, 4, 4], [3, 1, 1, 2, 1, 3, 1, 3]),
  (1000112122334344555, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 5, 5, 5], [3, 1, 1, 2, 1, 1, 2, 1, 3]), (100031113222333, [0, 0, 0, 3, 1, 1, 1, 3, 2, 2, 2, 3, 3, 3], [3, 1, 3, 1, 3, 1, 3]), (10001141422243334, [0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 4, 3, 3, 3, 4], [3, 1, 1, 2, 3, 1, 3, 1]),
  (1000112132324354455, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 4, 5, 5], [3, 1, 1, 1, 1, 1, 1, 3, 3]), (10001141422233434, [0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 3, 3, 4, 3, 4], [3, 1, 1, 2, 3, 1, 1, 2]), (100011313222333, [0, 0, 0, 1, 1, 3, 1, 3, 2, 2, 2, 3, 3, 3], [3, 1, 1, 2, 3, 1, 3]),
  (1000211122222, [0, 0, 0, 2, 1, 1, 1, 2, 2, 2, 2, 2], [3, 1, 3, 1, 3, 3]), (100021113232323, [0, 0, 0, 2, 1, 1, 1, 3, 2, 3, 2, 3, 2, 3], [3, 1, 3, 1, 1, 2, 2]), (1000112132324344555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 5, 5, 5], [3, 1, 1, 1, 1, 1, 1, 1, 3]),
  (10001121424243334, [0, 0, 0, 1, 1, 2, 1, 4, 2, 4, 2, 4, 3, 3, 3, 4], [3, 1, 1, 1, 1, 2, 3, 1]), (100031113232323, [0, 0, 0, 3, 1, 1, 1, 3, 2, 3, 2, 3, 2, 3], [3, 1, 3, 1, 1, 2, 2]), (10001121423243344, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 4, 3, 3, 4, 4], [3, 1, 1, 1, 1, 1, 3, 3]),
  (1000112132424343555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 5, 5, 5], [3, 1, 1, 1, 1, 2, 1, 1, 3]), (10001121322343444, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 4, 4, 4], [3, 1, 1, 1, 3, 1, 2, 3]), (100021112232333, [0, 0, 0, 2, 1, 1, 1, 2, 2, 3, 2, 3, 3, 3], [3, 1, 3, 1, 1, 2, 3]),
  (10004111423232434, [0, 0, 0, 4, 1, 1, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4], [3, 1, 3, 1, 1, 2, 1, 1]), (100011213223333, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 3, 3, 3], [3, 1, 1, 1, 3, 3, 3]), (1000112132234354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 5, 4, 5], [3, 1, 1, 1, 3, 1, 1, 1, 2]),
  (10001121422343434, [0, 0, 0, 1, 1, 2, 1, 4, 2, 2, 3, 4, 3, 4, 3, 4], [3, 1, 1, 1, 3, 1, 2, 2]), (100021213132233, [0, 0, 0, 2, 1, 2, 1, 3, 1, 3, 2, 2, 3, 3], [3, 1, 1, 1, 2, 3, 3]), (10001121223343444, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 4], [3, 1, 1, 2, 1, 1, 2, 3]),
  (1000111122222, [0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2], [3, 1, 3, 1, 3, 3]), (10004121213233444, [0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 3, 3, 4, 4, 4], [3, 1, 1, 2, 1, 1, 1, 3]), (100011212233333, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 3, 3, 3], [3, 1, 1, 2, 1, 3, 3]),
  (1000112122334354545, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 5, 4, 5], [3, 1, 1, 2, 1, 1, 1, 1, 2]), (100021313132223, [0, 0, 0, 2, 1, 3, 1, 3, 1, 3, 2, 2, 2, 3], [3, 1, 1, 2, 2, 3, 1]), (10001121224343434, [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4], [3, 1, 1, 2, 1, 1, 2, 2]),
  (100011212232333, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 3], [3, 1, 1, 2, 1, 2, 3]), (1000211121222, [0, 0, 0, 2, 1, 1, 1, 2, 1, 2, 2, 2], [3, 1, 3, 1, 2, 3]), (100011213222333, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 2, 3, 3, 3], [3, 1, 1, 1, 3, 1, 3]),
  (10001121323243444, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 4], [3, 1, 1, 1, 1, 1, 1, 3]), (100021212132333, [0, 0, 0, 2, 1, 2, 1, 2, 1, 3, 2, 3, 3, 3], [3, 1, 1, 2, 1, 1, 3]), (10001141423232434, [0, 0, 0, 1, 1, 4, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4], [3, 1, 1, 2, 1, 2, 1, 1]),
  (10001121423233444, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 3, 3, 4, 4, 4], [3, 1, 1, 1, 1, 2, 1, 3]), (100031212132333, [0, 0, 0, 3, 1, 2, 1, 2, 1, 3, 2, 3, 3, 3], [3, 1, 1, 2, 1, 1, 3]), (1000112132324354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5], [3, 1, 1, 1, 1, 1, 1, 1, 2]),
  (10004121213243434, [0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 4, 3, 4, 3, 4], [3, 1, 1, 2, 1, 1, 1, 2]), (1000112121222, [0, 0, 0, 1, 1, 2, 1, 2, 1, 2, 2, 2], [3, 1, 1, 2, 2, 3]), (100011213232333, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 3, 3, 3], [3, 1, 1, 1, 1, 2, 3]),
  (1000112122222, [0, 0, 0, 1, 1, 2, 1, 2, 2, 2, 2, 2], [3, 1, 1, 2, 3, 3]), (1000112132424353545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 5, 3, 5, 4, 5], [3, 1, 1, 1, 1, 2, 1, 2, 1]), (100011313232323, [0, 0, 0, 1, 1, 3, 1, 3, 2, 3, 2, 3, 2, 3], [3, 1, 1, 2, 1, 2, 2]),
  (10001111111, [0, 0, 0, 1, 1, 1, 1, 1, 1, 1], [3, 1, 3, 3, 3]), (10001121423243434, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4], [3, 1, 1, 1, 1, 1, 1, 2]), (100021213132323, [0, 0, 0, 2, 1, 2, 1, 3, 1, 3, 2, 3, 2, 3], [3, 1, 1, 1, 2, 1, 2]),
  (1000212121222, [0, 0, 0, 2, 1, 2, 1, 2, 1, 2, 2, 2], [3, 1, 1, 2, 2, 3]), (100011213232323, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 3, 2, 3], [3, 1, 1, 1, 1, 2, 2]), (1000112132425343545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5], [3, 1, 1, 1, 1, 1, 1, 1, 1]),
  (10004121314232434, [0, 0, 0, 4, 1, 2, 1, 3, 1, 4, 2, 3, 2, 4, 3, 4], [3, 1, 1, 1, 1, 1, 1, 1]), (10001121324243434, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 4], [3, 1, 1, 1, 1, 2, 1, 2]), (100031213132323, [0, 0, 0, 3, 1, 2, 1, 3, 1, 3, 2, 3, 2, 3], [3, 1, 1, 1, 2, 1, 2]),
  (1000212121212, [0, 0, 0, 2, 1, 2, 1, 2, 1, 2, 1, 2], [3, 1, 1, 2, 2, 2]), (101020213132233, [0, 1, 0, 2, 0, 2, 1, 3, 1, 3, 2, 2, 3, 3], [1, 1, 2, 1, 2, 3, 3]), (1010102112222, [0, 1, 0, 1, 0, 2, 1, 1, 2, 2, 2, 2], [1, 2, 1, 3, 3, 3]),
  (10101021223343444, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 4], [1, 2, 1, 1, 1, 1, 2, 3]), (1000102111222, [0, 0, 0, 1, 0, 2, 1, 1, 1, 2, 2, 2], [3, 1, 1, 3, 1, 3]), (102020212131333, [0, 2, 0, 2, 0, 2, 1, 2, 1, 3, 1, 3, 3, 3], [1, 2, 2, 1, 1, 2, 3]),
  (1000101121222, [0, 0, 0, 1, 0, 1, 1, 2, 1, 2, 2, 2], [3, 1, 2, 1, 2, 3]), (10000011111, [0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [3, 3, 1, 3, 3]), (101010212233333, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 3, 3, 3], [1, 2, 1, 1, 1, 3, 3]),
  (1010102122334354545, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 5, 4, 5], [1, 2, 1, 1, 1, 1, 1, 1, 2]), (101020312132233, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 2, 3, 3], [1, 1, 1, 1, 1, 3, 3]), (101010213222333, [0, 1, 0, 1, 0, 2, 1, 3, 2, 2, 2, 3, 3, 3], [1, 2, 1, 1, 3, 1, 3]),
  (1010101122222, [0, 1, 0, 1, 0, 1, 1, 2, 2, 2, 2, 2], [1, 2, 2, 1, 3, 3]), (10101021224343434, [0, 1, 0, 1, 0, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4], [1, 2, 1, 1, 1, 1, 2, 2]), (101010212232333, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 2, 3, 3, 3], [1, 2, 1, 1, 1, 2, 3]),
  (102020213131323, [0, 2, 0, 2, 0, 2, 1, 3, 1, 3, 1, 3, 2, 3], [1, 2, 2, 1, 2, 2, 1]), (10101021323243444, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 4], [1, 2, 1, 1, 1, 1, 1, 3]), (10101021423233444, [0, 1, 0, 1, 0, 2, 1, 4, 2, 3, 2, 3, 3, 4, 4, 4], [1, 2, 1, 1, 1, 2, 1, 3]),
  (10001011111, [0, 0, 0, 1, 0, 1, 1, 1, 1, 1], [3, 1, 2, 3, 3]), (1010202111222, [0, 1, 0, 2, 0, 2, 1, 1, 1, 2, 2, 2], [1, 1, 2, 3, 1, 3]), (10101041423232434, [0, 1, 0, 1, 0, 4, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4], [1, 2, 1, 1, 1, 2, 1, 1]),
  (1020202111212, [0, 2, 0, 2, 0, 2, 1, 1, 1, 2, 1, 2], [1, 2, 2, 3, 1, 2]), (101020212132333, [0, 1, 0, 2, 0, 2, 1, 2, 1, 3, 2, 3, 3, 3], [1, 1, 2, 1, 1, 1, 3]), (1010102132324354545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5], [1, 2, 1, 1, 1, 1, 1, 1, 2]),
  (1000102121212, [0, 0, 0, 1, 0, 2, 1, 2, 1, 2, 1, 2], [3, 1, 1, 1, 2, 2]), (10102031213243444, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 4, 3, 4, 4, 4], [1, 1, 1, 1, 1, 1, 1, 3]), (102020312121333, [0, 2, 0, 2, 0, 3, 1, 2, 1, 2, 1, 3, 3, 3], [1, 2, 1, 1, 2, 1, 3]),
  (1010102132424353545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 4, 3, 5, 3, 5, 4, 5], [1, 2, 1, 1, 1, 2, 1, 2, 1]), (1010102122222, [0, 1, 0, 1, 0, 2, 1, 2, 2, 2, 2, 2], [1, 2, 1, 1, 3, 3]), (101010213232333, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 3, 3, 3], [1, 2, 1, 1, 1, 2, 3]),
  (101010313232323, [0, 1, 0, 1, 0, 3, 1, 3, 2, 3, 2, 3, 2, 3], [1, 2, 1, 1, 1, 2, 2]), (10001010111, [0, 0, 0, 1, 0, 1, 0, 1, 1, 1], [3, 1, 2, 2, 3]), (10101021423243434, [0, 1, 0, 1, 0, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4], [1, 2, 1, 1, 1, 1, 1, 2]),
  (101010213232323, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 3, 2, 3], [1, 2, 1, 1, 1, 2, 2]), (1010102132425343545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5], [1, 2, 1, 1, 1, 1, 1, 1, 1]), (10101021324243434, [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 4], [1, 2, 1, 1, 1, 2, 1, 2]),
  (1010102121222, [0, 1, 0, 1, 0, 2, 1, 2, 1, 2, 2, 2], [1, 2, 1, 1, 2, 3]), (101020312132333, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 3, 3, 3], [1, 1, 1, 1, 1, 1, 3]), (102020312131323, [0, 2, 0, 2, 0, 3, 1, 2, 1, 3, 1, 3, 2, 3], [1, 2, 1, 1, 1, 2, 1]),
  (101020213132323, [0, 1, 0, 2, 0, 2, 1, 3, 1, 3, 2, 3, 2, 3], [1, 1, 2, 1, 2, 1, 2]), (100000000, [0, 0, 0, 0, 0, 0, 0, 0], [3, 3, 3, 3]), (10102031214243434, [0, 1, 0, 2, 0, 3, 1, 2, 1, 4, 2, 4, 3, 4, 3, 4], [1, 1, 1, 1, 1, 1, 1, 2]),
  (10101011111, [0, 1, 0, 1, 0, 1, 1, 1, 1, 1], [1, 2, 2, 3, 3]), (1010202121222, [0, 1, 0, 2, 0, 2, 1, 2, 1, 2, 2, 2], [1, 1, 2, 1, 2, 3]), (10101010111, [0, 1, 0, 1, 0, 1, 0, 1, 1, 1], [1, 2, 2, 2, 3]),
  (1020202121212, [0, 2, 0, 2, 0, 2, 1, 2, 1, 2, 1, 2], [1, 2, 2, 1, 2, 2]), (1010203121425343545, [0, 1, 0, 2, 0, 3, 1, 2, 1, 4, 2, 5, 3, 4, 3, 5, 4, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1]), (101020313132323, [0, 1, 0, 2, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3], [1, 1, 1, 1, 2, 1, 2]),
  (1010202121212, [0, 1, 0, 2, 0, 2, 1, 2, 1, 2, 1, 2], [1, 1, 2, 1, 2, 2]), (10101010101, [0, 1, 0, 1, 0, 1, 0, 1, 0, 1], [1, 2, 2, 2, 2]), (1010102021212, [0, 1, 0, 1, 0, 2, 0, 2, 1, 2, 1, 2], [1, 2, 1, 2, 1, 2]),
  (101020312132323, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 3, 2, 3], [1, 1, 1, 1, 1, 1, 2]), (10102041314232434, [0, 1, 0, 2, 0, 4, 1, 3, 1, 4, 2, 3, 2, 4, 3, 4], [1, 1, 1, 1, 1, 1, 1, 1]), (1010203141524253435, [0, 1, 0, 2, 0, 3, 1, 4, 1, 5, 2, 4, 2, 5, 3, 4, 3, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1])
]
/-- Discard the lower vector. -/
def project (d : Label) := (d.1,d.2.1)
/-- Fix the four leading rows to their explicitly displayed data. -/
def pin (r : Row) :=
  if r.tag == row000.tag then row000 else
  if r.tag == row001.tag then row001 else
  if r.tag == row003.tag then row003 else
  if r.tag == row004.tag then row004 else
  r
/-- Joint certification of a row, witness, label and lower vector. -/
def Included (r : Row) (w : Witness) : Prop :=
  (r.tag,w.tails,r.b) ∈ labels ∧ pin r = r ∧ check r = true ∧
    checkMatrix r w = true ∧ shortMax r = true ∧ shortMin r = true
end Kemeny.Roster
end RowNamesSource
noncomputable section SmallIsoSource
namespace Kemeny.Short
open Four Bounds Roster DartPerm
/-- Candidate permutations for the short tables. -/
def permutations (n : ℕ) : List (List ℕ) :=
  List.range n :: [
    [4,5,6,7,0,1,2,3,8,9,10,11,12,13],
    [1,0,3,2,6,7,4,5,12,13,14,15,8,9,10,11,16,17],
    [2,3,0,1,4,5,10,11,12,13,6,7,8,9,14,15],
    [1,0,6,7,8,9,2,3,4,5,11,10,14,15,12,13],
    [6,7,1,0,8,9,11,10,14,15,2,3,4,5,12,13],
    [3,2,10,11,12,13,0,1,4,5,7,6,14,15,8,9],
    [10,11,3,2,12,13,7,6,14,15,0,1,4,5,8,9],
    [7,6,11,10,14,15,1,0,8,9,3,2,12,13,4,5],
    [11,10,7,6,14,15,3,2,12,13,1,0,8,9,4,5]]
/-- Verify that every pair of vectors has a length-preserving map. -/
def orbit (t : List ℕ) (xs : List (List ℕ)) :=
  xs.all fun x => xs.all fun y => (permutations t.length).any fun p =>
    valid t p && preserves t p x y
/-- Add the full surplus to the specified coordinate. -/
def pointList (b : List ℕ) (m i : ℕ) : List ℕ :=
  (List.range b.length).map fun j => readAt b j + if j=i then m-b.sum else 0
/-- Check the winning row, feasibility and orbit of short maximizers. -/
def maxTest (m tag : ℕ) (xs : List (List ℕ)) : Bool :=
  labels.any fun (k,t,b) => k == tag && !xs.isEmpty && b.sum ≤ m &&
    xs.all (fun x => decide (x ∈ allocations b (m-b.sum))) && orbit t xs
/-- Check the winning row, marked coordinates and minimizing orbit. -/
def minTest (m tag : ℕ) (ix : List ℕ) : Bool :=
  labels.any fun (k,t,b) => k == tag && !ix.isEmpty && b.sum ≤ m &&
    ix.all (fun i => i < b.length) && orbit t (ix.map (pointList b m))
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
theorem max_cert : maxima.map Prod.fst = (List.range 8).map (· + 8) ∧ ∀ v ∈ maxima, 0 < v.2.2.1 ∧ maxTest v.1 v.2.2.2.1 v.2.2.2.2 = true := by sorry
theorem min_cert : minima.map Prod.fst = (List.range 10).map (· + 8) ∧ ∀ v ∈ minima, 0 < v.2.2.1 ∧ minTest v.1 v.2.2.2.1 v.2.2.2.2 = true := by sorry
theorem tail_label : (1010102122334354545,[0,1,0,1,0,2,1,2,2,3,3,4,3,5,4,5,4,5],[1,2,1,1,1,1,1,1,2]) ∈ labels := by sorry
theorem orbital {r s : Row} {u v : Witness} (hu : checkMatrix r u = true) (hv : checkMatrix s v = true) (ht : u.tails = v.tails) {xs : List (List ℕ)} (h : orbit u.tails xs = true) {x y : List ℕ} (hx : x ∈ xs) (hy : y ∈ xs) : RowIso.Same r u s v (RowList.unpack r x) (RowList.unpack s y) := by sorry
theorem max_info {m num den tag : ℕ} {xs : List (List ℕ)} (e : (m,num,den,tag,xs) ∈ maxima) : 0 < den ∧ xs ≠ [] ∧ ∃ t b, (tag,t,b) ∈ labels ∧ (∀ x ∈ xs, covers b x ∧ x.sum = m) ∧ orbit t xs = true := by sorry
theorem min_info {m num den tag : ℕ} {ix : List ℕ} (e : (m,num,den,tag,ix) ∈ minima) : 0 < den ∧ ix ≠ [] ∧ ∃ t b, (tag,t,b) ∈ labels ∧ b.sum ≤ m ∧ (∀ i ∈ ix, i < b.length) ∧ orbit t (ix.map (pointList b m)) = true := by sorry
end Kemeny.Short
end SmallIsoSource
noncomputable section MinRowSource
namespace Kemeny.Four
open Bounds Doubling
variable {r : Row} {w : Witness}
/-- Evaluate the scaled polynomial on one marked edge. -/
def rayValue (r : Row) (m i : ℕ) :=
  let x := m-r.b.sum
  let u := mulRow r r.b
  dot u r.b + 2*x*readAt u i + x*x*entry r.h i i
/-- The derivative of the scaled numerator at eighteen. -/
def gradient (r : Row) (i : ℕ) :=
  2*(readAt (mulRow r r.b) i+(18-r.b.sum)*entry r.h i i)
/-- Real length vector on a mark. -/
def point (r : Row) (m : ℕ) (i j : E r) :=
  valAt r r.b j + (↑(m-r.b.sum) : ℝ) * if j = i then 1 else 0
end Kemeny.Four
end MinRowSource
noncomputable section CatalogSource
namespace Kemeny.Catalog
open GraphK
variable {D V : Type} [Fintype D] [DecidableEq D] [DecidableEq V] {G : DartGraph D V}
/-- Numerator obtained directly from the original graph walk. -/
def num (G : DartGraph D V) (m : ℕ) (s : D) : ℝ := 2 * m * (value G s + 1/2)
end Kemeny.Catalog
end CatalogSource
noncomputable section RowGraphSource
namespace Kemeny.RowGraph
open Bounds Four CoreCode RowBounds Strand GraphK Doubling Offsets Profile FirstHit
variable {r : Row} {w : Witness} {m : ℕ}
variable {D V : Type} [Fintype D] [DecidableEq D] [DecidableEq V] {G : DartGraph D V}
  {hd : MinTwo G} (hw : checkMatrix r w = true)
/-- Quadratic score at integer lengths. -/
def value (r : Row) (w : Witness) (l : E r → ℤ) : ℝ := form (table r w) (liftInt l)
end Kemeny.RowGraph
end RowGraphSource
noncomputable section ShortMaxSource
namespace Kemeny.Short
open Four Bounds Roster RowList RowBounds RowGraph Offsets
variable {r s : Row} {u v : Witness} {m num den tag : ℕ} {xs : List (List ℕ)}
  {l : E r → ℤ} {k : E s → ℤ}
theorem lookup (h : Included r u) {t b : List ℕ} (mem : (r.tag,t,b) ∈ labels) : u.tails = t ∧ r.b = b := by sorry
theorem max_bound (e : (m,num,den,tag,xs) ∈ maxima) (h : Included r u) (hl : admissible (B r) m l) : (den : ℝ)*value r u l ≤ num ∧ ((den : ℝ)*value r u l = num ↔ tag = r.tag ∧ pack r l ∈ xs) := by sorry
theorem max_attained (e : (m,num,den,tag,xs) ∈ maxima) : ∃ r u l, Included r u ∧ admissible (B r) m l ∧ (den : ℝ)*value r u l = num := by sorry
theorem max_class (e : (m,num,den,tag,xs) ∈ maxima) (h : Included r u) (g : Included s v) (hl : admissible (B r) m l) (hk : admissible (B s) m k) (a : (den:ℝ)*value r u l = num) (b : (den:ℝ)*value s v k = num) : RowIso.Same r u s v l k := by sorry
end Kemeny.Short
end ShortMaxSource
noncomputable section MinTailSource
namespace Kemeny.MinTail
variable {E : Type*} [Fintype E] [DecidableEq E]
/-- Allocate all excess over the baseline to the marked edge. -/
def lengths (b : E → ℤ) (e : E) (m : ℕ) (i : E) : ℤ :=
  b i + if i = e then (m : ℤ) - ∑ j, b j else 0
end Kemeny.MinTail
end MinTailSource
noncomputable section RowRaySource
namespace Kemeny.Short
open Bounds Four RowBounds RowList RowGraph Roster Offsets
variable {r : Row} {u : Witness} {m : ℕ} {l : E r → ℤ}
/-- Length vector placing all surplus at a single edge. -/
def ray (r : Row) (m : ℕ) (i : E r) := MinTail.lengths (B r) i m
theorem sum_b : ∑ i, B r i = (r.b.sum : ℤ) := by sorry
theorem enough (hl : admissible (B r) m l) : r.b.sum ≤ m := by sorry
theorem ray_ok (i : E r) (h : r.b.sum ≤ m) : admissible (B r) m (ray r m i) := by sorry
theorem ray_list (i : E r) (h : r.b.sum ≤ m) : ray r m i = unpack r (pointList r.b m i.val) := by sorry
theorem ray_real (i : E r) (h : r.b.sum ≤ m) : liftInt (ray r m i) = point r m i := by sorry
theorem ray_score (h : Included r u) (i : E r) (hm : r.b.sum ≤ m) : (r.denom : ℝ)*value r u (ray r m i) = rayValue r m i.val := by sorry
theorem extreme (h : Included r u) (hl : admissible (B r) m l) (ho : ∀ k, admissible (B r) m k → value r u l ≤ value r u k) : ∃ i, l = ray r m i := by sorry
theorem from_rays (h : Included r u) (hl : admissible (B r) m l) {z : ℝ} (lo : ∀ i, z ≤ value r u (ray r m i)) : z ≤ value r u l := by sorry
theorem by_marks (h : Included r u) (hl : admissible (B r) m l) {z : ℝ} {A : E r → Prop} (test : ∀ i, z ≤ value r u (ray r m i) ∧ (value r u (ray r m i) = z ↔ A i)) : z ≤ value r u l ∧ (value r u l = z ↔ ∃ i, A i ∧ l = ray r m i) := by sorry
end Kemeny.Short
end RowRaySource
noncomputable section ShortMinSource
namespace Kemeny.Short
open Bounds Four RowBounds RowList RowGraph Roster Offsets
variable {r s : Row} {u v : Witness} {m num den tag : ℕ} {ix : List ℕ}
  {l : E r → ℤ} {k : E s → ℤ}
theorem min_bound (e : (m,num,den,tag,ix) ∈ minima) (h : Included r u) (hl : admissible (B r) m l) : (num:ℝ)/den ≤ value r u l ∧ (value r u l = (num:ℝ)/den ↔ ∃ i : E r, (tag = r.tag ∧ i.val ∈ ix) ∧ l = ray r m i) := by sorry
theorem min_attained (e : (m,num,den,tag,ix) ∈ minima) : ∃ r u l, Included r u ∧ admissible (B r) m l ∧ value r u l = (num:ℝ)/den := by sorry
theorem min_class (e : (m,num,den,tag,ix) ∈ minima) (h : Included r u) (g : Included s v) (hl : admissible (B r) m l) (hk : admissible (B s) m k) (a : value r u l = (num:ℝ)/den) (b : value s v k = (num:ℝ)/den) : RowIso.Same r u s v l k := by sorry
/-- Sharp minimum numerator from eighteen edges. -/
def tailScore (m : ℕ) : ℝ := 2*(m:ℝ)^2+152*(m:ℝ)/5-178/(3:ℕ)
theorem tail_bound (hm : 18 ≤ m) (h : Included r u) (hl : admissible (B r) m l) : tailScore m ≤ value r u l ∧ (value r u l = tailScore m ↔ ∃ i : E r, (r.tag = 1010102122334354545 ∧ i.val = 4) ∧ l = ray r m i) := by sorry
theorem tail_attained (hm : 18 ≤ m) : ∃ r u l, Included r u ∧ admissible (B r) m l ∧ value r u l = tailScore m := by sorry
theorem tail_class (hm : 18 ≤ m) (h : Included r u) (g : Included s v) (hl : admissible (B r) m l) (hk : admissible (B s) m k) (a : value r u l = tailScore m) (b : value s v k = tailScore m) : RowIso.Same r u s v l k := by sorry
end Kemeny.Short
end ShortMinSource
noncomputable section Sharp4Source
namespace Kemeny.Short
open Bounds Four RowBounds RowGraph Roster Offsets GraphK Strand
/-- Existence, sharp comparison and uniqueness of the equality class. -/
def Exact (m : ℕ) (cmp : ℝ → ℝ → Prop) (q : ℝ) :=
  ∃ (D V : Type) (_f : Fintype D) (_v : Fintype V) (_d : DecidableEq D) (_u : DecidableEq V)
    (G : DartGraph D V), MinTwo G ∧ G.Connected ∧ Simple G ∧ Fintype.card D = 2*m ∧
    m+1 = Fintype.card V + 4 ∧ (∀ i, Catalog.num G m i = q) ∧
    ∀ (F W : Type) [Fintype F] [Fintype W] [DecidableEq F] [DecidableEq W]
      (H : DartGraph F W), MinTwo H → H.Connected → Simple H → Fintype.card F = 2*m →
       m+1 = Fintype.card W + 4 → ∀ j, cmp (Catalog.num H m j) q ∧
         (Catalog.num H m j = q → Nonempty (Iso H G))
variable {m num den tag : ℕ}
theorem transfer {q : ℝ} {cmp : ℝ → ℝ → Prop} (att : ∃ r u l, Included r u ∧ admissible (B r) m l ∧ RowGraph.value r u l = q) (test : ∀ r u l, Included r u → admissible (B r) m l → cmp (RowGraph.value r u l) q) (uniq : ∀ r u s v l k, Included r u → Included s v → admissible (B r) m l → admissible (B s) m k → RowGraph.value r u l = q → RowGraph.value s v k = q → RowIso.Same r u s v l k) : Exact m cmp q := by sorry
theorem maximum {xs : List (List ℕ)} (e : (m,num,den,tag,xs) ∈ maxima) : Exact m (· ≤ ·) ((num:ℝ)/den) := by sorry
theorem minimum {ix : List ℕ} (e : (m,num,den,tag,ix) ∈ minima) : Exact m (· ≥ ·) ((num:ℝ)/den) := by sorry
theorem minimum_tail (hm : 18 ≤ m) : Exact m (· ≥ ·) (tailScore m) := by sorry
end Kemeny.Short
end Sharp4Source
