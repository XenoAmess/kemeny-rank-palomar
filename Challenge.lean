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
public import Mathlib.Algebra.Order.Floor.Ring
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
noncomputable section OffsetsSource
namespace Kemeny.Offsets
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
variable {ι : Type*} [Fintype ι]
/-- A residue progression with a rational slope, linear penalties and coercive loss. -/
structure Ray (ι R : Type*) [Fintype ι] [Field R] [LinearOrder R] where
  r : ℕ
  L : ℕ
  b : ι → ℤ
  p : ι → R
  q : ι → ℤ
  g : ι → R
  D : (ι → R) → R
  period_pos : 0 < L
  p_nonneg : ∀ i, 0 ≤ p i
  p_sum : ∑ i, p i = 1
  integral : ∀ i, (q i : R) = L * p i
  g_nonneg : ∀ i, 0 ≤ g i
  complementary : ∑ i, g i * p i = 0
  coercive : ∀ y, ∑ i, y i = 0 → ∑ i, y i ^ 2 ≤ 3 * D y
namespace Ray
variable (A : Ray ι R)
/-- Edge count at progression index k. -/
def mass (k : ℕ) : ℕ := A.r + k * A.L
/-- An integral offset translated by k slope increments. -/
def translate (k : ℕ) (x : ι → ℤ) (i : ι) : ℤ := x i + k * A.q i
/-- The prescribed total and coordinate lower bounds. -/
def feasible (k : ℕ) (l : ι → ℤ) : Prop :=
  ∑ i, l i = (A.mass k : ℤ) ∧ ∀ i, A.b i ≤ l i
/-- Weighted excess above the integral lower bounds. -/
def penalty (l : ι → ℤ) : R := ∑ i, A.g i * ((l i : R) - A.b i)
/-- Length minus the continuous slope times the total. -/
def displacement (m : ℕ) (l : ι → ℤ) (i : ι) : R := (l i : R) - m * A.p i
/-- Total times the penalty plus the quadratic displacement loss. -/
def loss (k : ℕ) (l : ι → ℤ) : R :=
  A.mass k * A.penalty l + A.D (A.displacement (A.mass k) l)
/-- A feasible point minimizing this loss. -/
def optimal (k : ℕ) (l : ι → ℤ) : Prop :=
  A.feasible k l ∧ ∀ l', A.feasible k l' → A.loss k l ≤ A.loss k l'
end Ray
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
noncomputable section SupportSource
namespace Kemeny.Support
open Offsets
variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {H : ι → ι → K}
/-- Vanishing outside the specified coordinate set. -/
def Supported (s : Finset ι) (x : ι → K) : Prop := ∀ i, i ∉ s → x i = 0
/-- Zero total and support inside the face. -/
def Tangent (s : Finset ι) (x : ι → K) : Prop := Supported s x ∧ ∑ i, x i = 0
/-- The bilinear form induced by the matrix. -/
def cross (H : ι → ι → K) (x y : ι → K) : K := dot x (action H y)
/-- The sharp one-third negative curvature inequality on the zero-sum space. -/
def Curved (H : ι → ι → K) : Prop :=
  ∀ y, ∑ i, y i = 0 → ∑ i, y i ^ 2 ≤ 3 * (-form H y)
/-- The product of the denominators of all rational coordinates. -/
def denominator (p : ι → ℚ) : ℕ := ∏ i, (p i).den
/-- Scalar extension of a rational matrix. -/
def extend (A : ι → ι → ℚ) (i j : ι) : K := A i j
/-- Coordinatewise scalar extension of a rational vector. -/
def liftRat (p : ι → ℚ) (i : ι) : K := p i
end Kemeny.Support
end SupportSource
noncomputable section CoreCodeSource
namespace Kemeny.CoreCode
open Doubling
variable {V : Type}
/-- A graph whose reversal flips the Boolean orientation. -/
def pairedCore {I : Type} (f : Dart I → V) : DartGraph (Dart I) V where
  tail := f
  rev := Equiv.prodCongr (Equiv.refl _) (⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩ : Bool ≃ Bool)
  invol := by rintro ⟨d,b⟩; cases b <;> rfl
  fixedFree := by rintro ⟨d,b⟩ h; cases b <;> cases h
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
theorem min_three : (model r w).MinThree := by sorry
end Kemeny.Four
end MatrixProofSource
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
noncomputable section TraceSource
namespace Kemeny.Trace
open Bounds Four
/-- A signed length vector and the common scaled gradient on free coordinates. -/
structure Node where
  x : List ℤ
  c : ℤ
/-- Read an integer coordinate, with a default outside its domain. -/
def get (x : List ℤ) (i : ℕ) := x[i]?.getD 0
/-- Integer row product. -/
def product (a : List ℕ) (x : List ℤ) := (List.zipWith (fun (i : ℕ) (j : ℤ) => (i : ℤ) * j) a x).sum
/-- A coordinate of the scaled gradient. -/
def coeff (r : Row) (u : Node) (i : ℕ) := product (r.h[i]?.getD []) u.x
/-- Check dimension and positive normalizing mass. -/
def initOK (r : Row) (u : Node) : Bool := u.x.length == r.b.length && u.x.sum > 0
/-- Pinned coordinates vanish and all free gradients agree. -/
def active (r : Row) (s : List ℕ) (u : Node) : Bool :=
  initOK r u && (List.range r.b.length).all fun i =>
    if i ∈ s then get u.x i == 0 else coeff r u i == u.c
/-- All strictly negative coordinates. -/
def neg (r : Row) (u : Node) := (List.range r.b.length).filter (fun i => get u.x i < 0)
/-- Check each active set including the first nonnegative iterate. -/
def runOK (r : Row) (s : List ℕ) : List Node → Bool
  | [] => false
  | [u] => active r s u && (neg r u).isEmpty
  | u::v::t => active r s u && !(neg r u).isEmpty && runOK r (s ++ neg r u) (v::t)
/-- Normalized endpoint with an integral parameter numerator. -/
structure Knot extends Node where
  t : ℕ
/-- Scaled slack at an endpoint. -/
def enough (r : Row) (a : Knot) (i : ℕ) := get a.x i - (a.t : ℤ) * readAt r.b i
/-- Feasibility and upper bounds on the endpoint gradients. -/
def knotOK (r : Row) (a : Knot) : Bool :=
  initOK r a.toNode && (List.range r.b.length).all fun i =>
    0 ≤ enough r a i && coeff r a.toNode i ≤ a.c
/-- Check strict order and a common complementarity branch on each coordinate. -/
def intervalOK (r : Row) (a b : Knot) : Bool :=
  knotOK r a && knotOK r b && (a.t : ℤ)*b.x.sum < b.t*a.x.sum &&
    (List.range r.b.length).all fun i =>
      (enough r a i == 0 && enough r b i == 0) ||
      (coeff r a.toNode i == a.c && coeff r b.toNode i == b.c)
/-- Verify the sequence all the way to the collapsed simplex. -/
def chainOK (r : Row) (a : Knot) : List Knot → Bool
  | [] => knotOK r a && a.x.sum == (a.t : ℤ)*r.b.sum
  | b::rest => intervalOK r a b && chainOK r b rest
/-- There are witnesses of the prescribed trace and segment lengths. -/
def verified (r : Row) (steps pieces : ℕ) :=
  ∃ (xs : List Node) (a : Knot) (ys : List Knot),
    xs.length = steps+1 ∧ ys.length = pieces ∧ a.t = 0 ∧
    runOK r [] xs = true ∧ chainOK r a ys = true
end Kemeny.Trace
end TraceSource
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
noncomputable section TraceAuxSource
namespace Kemeny.Trace
open Four Bounds
variable {r : Row} {w : Witness} {u : Node} {k : ℕ}
theorem scale_sum {x : List ℤ} (hi : x.length = k) : x.sum = ∑ i : Fin k, get x i.val := by sorry
theorem dot_eq {a : List ℕ} {x : List ℤ} (ha : a.length = k) (hx : x.length = k) : product a x = ∑ i : Fin k, (readAt a i.val : ℤ) * get x i.val := by sorry
/-- Normalize a signed iterate to mass one. -/
def xval (r : Row) (u : Node) (i : E r) : ℝ := get u.x i.val / (u.x.sum : ℝ)
/-- The normalized gradient level. -/
def lambda (r : Row) (u : Node) : ℝ := u.c / ((r.denom : ℝ)*u.x.sum)
/-- The rational parameter viewed as a real number. -/
def time (a : Knot) : ℝ := a.t / (a.x.sum : ℝ)
theorem ok (h : initOK r u = true) : u.x.length = r.b.length ∧ 0 < (u.x.sum : ℝ) := by sorry
theorem normalized (h : initOK r u = true) : ∑ i, xval r u i = 1 := by sorry
variable (h : check r = true) (hw : checkMatrix r w = true) (hc : (model r w).Connected)
  (hu : initOK r u = true)
include h hu in
theorem positive : 0 < (r.denom : ℝ)*u.x.sum := by sorry
include h hw hc hu in
theorem gradient (i : E r) : ((r.denom : ℝ) * u.x.sum) * Offsets.action (table r w) (xval r u) i = coeff r u i.val := by sorry
include h hw hc hu in
theorem equal (i : E r) (he : coeff r u i.val = u.c) : Offsets.action (table r w) (xval r u) i = lambda r u := by sorry
end Kemeny.Trace
end TraceAuxSource
noncomputable section RadiusSource
namespace Kemeny.Radius
open Offsets
variable {ι : Type*} [Fintype ι] {H : ι → ι → ℝ} {x b : ι → ℝ} {m : ℝ}
/-- A global maximizer on a real simplex with lower bounds. -/
def Best (H : ι → ι → ℝ) (b : ι → ℝ) (m : ℝ) (x : ι → ℝ) : Prop :=
  (∑ i, x i) = m ∧ (∀ i, b i ≤ x i) ∧
  ∀ y, (∑ i, y i) = m → (∀ i, b i ≤ y i) → form H y ≤ form H x
/-- An upper bound on marginal scores attained at all slack coordinates. -/
def Stationary (H : ι → ι → ℝ) (b x : ι → ℝ) (c : ℝ) : Prop :=
  ∀ i, action H x i ≤ c ∧ (b i < x i → action H x i = c)
variable {B : ι → ℤ} {M : ℕ}
/-- Coordinate floors with optional upward rounding at nonintegral coordinates. -/
def Rounded (x : ι → ℝ) (z : ι → ℤ) : Prop :=
  ∀ i, z i = ⌊x i⌋ ∨ (z i = ⌊x i⌋ + 1 ∧ (⌊x i⌋ : ℝ) < x i)
end Kemeny.Radius
end RadiusSource
noncomputable section TracePathSource
namespace Kemeny.Trace
open Bounds Four Offsets
variable {r : Row} {w : Witness} {a b : Knot}
/-- Scalar affine interpolation. -/
def blend (q x y : ℝ) := (1-q)*x+q*y
/-- The candidate segment between consecutive endpoints. -/
def piece (r : Row) (a b : Knot) (q : ℝ) (i : E r) :=
  blend q (xval r a.toNode i) (xval r b.toNode i)
/-- Optimality throughout every consecutive interval with strict ordering and terminal condition. -/
def segments (r : Row) (w : Witness) (a : Knot) : List Knot → Prop
  | [] => time a * r.b.sum = 1
  | b :: tail =>
    time a < time b ∧
    (∀ q : ℝ, 0 ≤ q → q ≤ 1 → Radius.Best (table r w)
      (fun i => blend q (time a) (time b) * valAt r r.b i) 1 (piece r a b q)) ∧
    segments r w b tail
theorem linear_grad (a b : Knot) (q : ℝ) (i : E r) : action (table r w) (piece r a b q) i = blend q (action (table r w) (xval r a.toNode) i) (action (table r w) (xval r b.toNode) i) := by sorry
theorem slack (a : Knot) (i : E r) : xval r a.toNode i - time a * valAt r r.b i = (enough r a i.val : ℝ) / a.x.sum := by sorry
theorem init_knot (ha : knotOK r a = true) : initOK r a.toNode = true := by sorry
variable (h : check r = true) (hw : checkMatrix r w = true)
  (hc : (model r w).Connected)
include h hw hc
theorem limits (ha : knotOK r a = true) (i : E r) : time a * valAt r r.b i ≤ xval r a.toNode i ∧ action (table r w) (xval r a.toNode) i ≤ lambda r a.toNode := by sorry
theorem interpolate (hi : intervalOK r a b = true) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) : Radius.Best (table r w) (fun i => blend q (time a) (time b) * valAt r r.b i) 1 (piece r a b q) := by sorry
theorem covers {xs : List Knot} (hs : chainOK r a xs = true) : segments r w a xs := by sorry
theorem piece_count {steps p : ℕ} (hv : verified r steps p) : ∃ (a : Knot) (xs : List Knot), time a = 0 ∧ xs.length = p ∧ segments r w a xs := by sorry
end Kemeny.Trace
end TracePathSource
noncomputable section ResistanceSource
namespace Kemeny.Resistance
open FirstHit Doubling Offsets
variable {ι V : Type*} [Fintype ι] [DecidableEq V] (G : DartGraph (Dart ι) V)
/-- The incidence current from an edge node to the tail fiber. -/
def flux (w : ι → ℝ) (i : Dart ι) : ℝ :=
  (duplicate w i - G.mean (duplicate w) (G.tail i)) / G.weight i
/-- The sum of both incidence currents. -/
def L (w : ι → ℝ) (e : ι) : ℝ := ∑ b : Bool, flux G w (e,b)
/-- Half the incidence current sum, the weighted edge Laplacian. -/
def laplacian (w : ι → ℝ) (e : ι) : ℝ := L G w e / 2
theorem sum_laplacian (w : ι → ℝ) : ∑ e, laplacian G w e = 0 := by sorry
variable [DecidableEq ι]
variable (hd : G.MinThree) (hc : G.Connected)
/-- The dart potential generated by a paired source. -/
def response (y : ι → ℝ) := act (G.fundamental hd hc) (duplicate y)
/-- Half the paired response after subtraction of the edge load. -/
def potential (y : ι → ℝ) (e : ι) : ℝ :=
  ((∑ b : Bool, response G hd hc y (e,b)) - y e) / 2
variable (hr : ∀ i, (G.rev i).1 = i.1) {y : ι → ℝ}
include hr
/-- The negative matrix action centered at its coordinate mean. -/
def curvature (y : ι → ℝ) (e : ι) : ℝ :=
  (∑ j, action (H (G.fundamental hd hc)) y j) / (Fintype.card ι : ℝ) -
    action (H (G.fundamental hd hc)) y e
end Kemeny.Resistance
end ResistanceSource
noncomputable section ReductionSource
namespace Kemeny.Reduction
open Doubling Offsets Resistance
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
variable (G : DartGraph (Dart ι) V) (hd : G.MinThree) (hc : G.Connected)
  (hr : ∀ i, (G.rev i).1 = i.1)
/-- Unit current injected at e and extracted at f. -/
def inject (e f i : ι) : ℝ := (if i=e then 1 else 0) - (if i=f then 1 else 0)
/-- The zero-mean line-network solution and its voltage drop. -/
def EdgeOhms (e f : ι) (r : ℝ) : Prop :=
  ∃ w, (∑ i, w i) = 0 ∧ laplacian G w = inject e f ∧ r = w e - w f
end Kemeny.Reduction
end ReductionSource
noncomputable section ObstacleSource
namespace Kemeny.Obstacle
variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-- Connected symmetric nonnegative conductances and a unit-sum signed load. -/
structure Data (ι K : Type*) [Fintype ι] [Field K] [LinearOrder K] where
  w : ι → ι → K
  symm : ∀ i j, w i j = w j i
  nonneg : ∀ i j, 0 ≤ w i j
  connected : ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ →
    ∃ i ∈ s, ∃ j ∉ s, 0 < w i j
  a : ι → K
  mass : ∑ i, a i = 1
namespace Data
variable (D : Data ι K)
/-- The conductance-weighted Laplacian. -/
def L (u : ι → K) (i : ι) : K := ∑ j, D.w i j * (u i - u j)
/-- Initial load plus the Laplacian of the potential. -/
def p (u : ι → K) (i : ι) : K := D.a i + D.L u i
theorem dirichlet (s : Finset ι) (hs : s ≠ Finset.univ) (f : ι → K) :
    ∃ u : ι → K, (∀ i, i ∉ s → u i = 0) ∧ ∀ i ∈ s, D.L u i = f i := by sorry
/-- A removed set with zero residual inside and zero potential outside. -/
structure State where
  removed : Finset ι
  u : ι → K
  outside : ∀ i, i ∉ removed → u i = 0
  inside : ∀ i ∈ removed, D.p u i = 0
/-- The empty removed set and zero potential. -/
def initial : D.State where
  removed := ∅
  u := 0
  outside _ _ := rfl
  inside := by simp
variable {D} (S : D.State)
namespace State
/-- The current set augmented by all strictly negative coordinates. -/
noncomputable def enlarged : Finset ι := by
  classical
  exact Finset.univ.filter fun i => i ∈ S.removed ∨ D.p S.u i < 0
theorem proper : S.enlarged ≠ Finset.univ := by sorry
/-- The Dirichlet solve for the enlarged set. -/
noncomputable def step : D.State where
  removed := S.enlarged
  u := (D.dirichlet S.enlarged S.proper (fun i => -D.a i)).choose
  outside := (D.dirichlet S.enlarged S.proper (fun i => -D.a i)).choose_spec.1
  inside i hi := by
    rw [p, (D.dirichlet S.enlarged S.proper (fun i => -D.a i)).choose_spec.2 i hi, add_neg_cancel]
end State
variable (D)
/-- The iterate after a given number of simultaneous updates. -/
noncomputable def run : ℕ → D.State
  | 0 => D.initial
  | n + 1 => (run n).step
/-- Nonnegative complementary potential and residual for the initial load. -/
def Solves (u : ι → K) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ D.p u i) ∧ ∀ i, u i * D.p u i = 0
/-- A complementary solution with both unknowns specified for an arbitrary load. -/
structure Pair (f u p : ι → K) : Prop where
  potential : ∀ i, 0 ≤ u i
  residual : ∀ i, 0 ≤ p i
  equation : ∀ i, p i = f i + D.L u i
  complementary : ∀ i, u i * p i = 0
variable {D} {f g u v p q : ι → K}
/-- A signed affine load as a function of the lower-bound parameter. -/
def load (ρ b : ι → K) (t : K) (i : ι) : K := ρ i - t * b i
/-- An affine interpolation of two vectors. -/
def blend (r : K) (x y : ι → K) (i : ι) : K := (1 - r) * x i + r * y i
end Data
end Kemeny.Obstacle
end ObstacleSource
noncomputable section LineNetworkSource
namespace Kemeny.LineNetwork
open Doubling Resistance Reduction Offsets Obstacle
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
variable (G : DartGraph (Dart ι) V) (hd : G.MinThree) (hc : G.Connected)
  (hr : ∀ i, (G.rev i).1 = i.1)
/-- The coordinate unit vector. -/
def basis (j i : ι) : ℝ := if i=j then 1 else 0
/-- Off-diagonal conductances recovered from the edge Laplacian. -/
def conductance (i j : ι) : ℝ := if i=j then 0 else -laplacian G (basis i) j
theorem symm (i j : ι) : conductance G i j = conductance G j i := by sorry
include hd in
theorem nonneg (i j : ι) : 0 ≤ conductance G i j := by sorry
include hd hc hr in
theorem connected (s : Finset ι) (hs : s.Nonempty) (hp : s ≠ Finset.univ) : ∃ i ∈ s, ∃ j ∉ s, 0 < conductance G i j := by sorry
/-- The affine load from one column of the Laplacian times the objective matrix. -/
def loadAt (H : ι → ι → ℝ) (e i : ι) : ℝ :=
  basis e i + laplacian G (action H (basis e)) i
/-- The connected edge conductance network with the load from the reference edge. -/
def data (hd : G.MinThree) (hc : G.Connected) (hr : ∀ i, (G.rev i).1 = i.1)
    (e : ι) : Data ι ℝ where
  w := conductance G
  nonneg := nonneg G hd
  symm := symm G
  connected := connected G hd hc hr
  a := loadAt G (H (G.fundamental hd hc)) e
  mass := by simp [loadAt,Finset.sum_add_distrib,sum_laplacian,basis]
end Kemeny.LineNetwork
end LineNetworkSource
noncomputable section TraceRunSource
namespace Kemeny.Trace
open Bounds Four Obstacle
variable {r : Row} {w : Witness}
/-- The edge network of the paired model with a chosen load column. -/
def network (hw : checkMatrix r w = true) (hc : (model r w).Connected) (e : E r) :=
  LineNetwork.data (model r w) (min_three hw) hc (fun _ => rfl) e
variable (h : check r = true) (hw : checkMatrix r w = true)
  (hc : (model r w).Connected) (e : E r)
include h
theorem iterate {u : Node} {s : List ℕ} (ha : active r s u = true) (n : ℕ)
    (hs : ∀ i : E r, i.val ∈ s ↔ i ∈ ((network hw hc e).run n).removed) :
    let D := network hw hc e
    D.p (D.run n).u = xval r u := by sorry
theorem additions {u : Node} {s : List ℕ} (ha : active r s u = true) (n : ℕ)
    (hs : ∀ i : E r, i.val ∈ s ↔ i ∈ ((network hw hc e).run n).removed) (i : E r) :
    let D := network hw hc e
    i.val ∈ neg r u ↔ D.p (D.run n).u i < 0 := by sorry
theorem count (xs : List Node) {n d : ℕ} {s : List ℕ}
    (hs : ∀ i : E r, i.val ∈ s ↔ i ∈ ((network hw hc e).run n).removed)
    (hl : xs.length = d+1) (hr : runOK r s xs = true) :
    let D := network hw hc e
    D.Solves (D.run (n+d)).u ∧ ∀ j, n ≤ j → j < n+d → ¬ D.Solves (D.run j).u := by sorry
theorem strict_steps {steps pieces : ℕ} (hv : verified r steps pieces) :
    let D := network hw hc e
    D.Solves (D.run steps).u ∧ ∀ j < steps, ¬ D.Solves (D.run j).u := by sorry
end Kemeny.Trace
end TraceRunSource
noncomputable section RowConnectedSource
namespace Kemeny.Four
open Bounds Doubling FirstHit DartGraph
variable {r : Row} {w : Witness}
theorem invariant (hw : checkMatrix r w = true) (f : Dart (E r) → ℝ) (hi : ∀ i j, (model r w).kernel i j ≠ 0 → f i = f j) (b : Dart (E r)) : f b = ∑ a, f a * (1 / Fintype.card (Dart (E r)) : ℝ) := by sorry
theorem connected (hw : checkMatrix r w = true) : (model r w).Connected := by sorry
end Kemeny.Four
end RowConnectedSource
noncomputable section CheckedRowsSource
namespace Kemeny.Four
open Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
/-- The complete input list of identifiers and dart tails used in this test. -/
def ids : List (ℕ × List ℕ) := [
  (1000112132234354455, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 4, 5, 5]), (10001121422333444, [0, 0, 0, 1, 1, 2, 1, 4, 2, 2, 3, 3, 3, 4, 4, 4]), (1000112122334354455, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 4, 5, 5]), (100021113222333, [0, 0, 0, 2, 1, 1, 1, 3, 2, 2, 2, 3, 3, 3]),
  (10004111422243334, [0, 0, 0, 4, 1, 1, 1, 4, 2, 2, 2, 4, 3, 3, 3, 4]), (10001121224333444, [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 3, 3, 4, 4, 4]), (1000112122334344555, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 5, 5, 5]), (100031113222333, [0, 0, 0, 3, 1, 1, 1, 3, 2, 2, 2, 3, 3, 3]),
  (10001141422243334, [0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 4, 3, 3, 3, 4]), (1000112132324354455, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 4, 5, 5]), (10001141422233434, [0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 3, 3, 4, 3, 4]), (100011313222333, [0, 0, 0, 1, 1, 3, 1, 3, 2, 2, 2, 3, 3, 3]),
  (1000211122222, [0, 0, 0, 2, 1, 1, 1, 2, 2, 2, 2, 2]), (100021113232323, [0, 0, 0, 2, 1, 1, 1, 3, 2, 3, 2, 3, 2, 3]), (1000112132324344555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 5, 5, 5]), (10001121424243334, [0, 0, 0, 1, 1, 2, 1, 4, 2, 4, 2, 4, 3, 3, 3, 4]),
  (100031113232323, [0, 0, 0, 3, 1, 1, 1, 3, 2, 3, 2, 3, 2, 3]), (10001121423243344, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 4, 3, 3, 4, 4]), (1000112132424343555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 5, 5, 5]), (10001121322343444, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 4, 4, 4]),
  (100021112232333, [0, 0, 0, 2, 1, 1, 1, 2, 2, 3, 2, 3, 3, 3]), (10004111423232434, [0, 0, 0, 4, 1, 1, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4]), (100011213223333, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 3, 3, 3]), (1000112132234354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 5, 4, 5]),
  (10001121422343434, [0, 0, 0, 1, 1, 2, 1, 4, 2, 2, 3, 4, 3, 4, 3, 4]), (100021213132233, [0, 0, 0, 2, 1, 2, 1, 3, 1, 3, 2, 2, 3, 3]), (10001121223343444, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 4]), (1000111122222, [0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2]),
  (10004121213233444, [0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 3, 3, 4, 4, 4]), (100011212233333, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 3, 3, 3]), (1000112122334354545, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 5, 4, 5]), (100021313132223, [0, 0, 0, 2, 1, 3, 1, 3, 1, 3, 2, 2, 2, 3]),
  (10001121224343434, [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4]), (100011212232333, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 3]), (1000211121222, [0, 0, 0, 2, 1, 1, 1, 2, 1, 2, 2, 2]), (100011213222333, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 2, 3, 3, 3]),
  (10001121323243444, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 4]), (100021212132333, [0, 0, 0, 2, 1, 2, 1, 2, 1, 3, 2, 3, 3, 3]), (10001141423232434, [0, 0, 0, 1, 1, 4, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4]), (10001121423233444, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 3, 3, 4, 4, 4]),
  (100031212132333, [0, 0, 0, 3, 1, 2, 1, 2, 1, 3, 2, 3, 3, 3]), (1000112132324354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5]), (10004121213243434, [0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 4, 3, 4, 3, 4]), (1000112121222, [0, 0, 0, 1, 1, 2, 1, 2, 1, 2, 2, 2]),
  (100011213232333, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 3, 3, 3]), (1000112122222, [0, 0, 0, 1, 1, 2, 1, 2, 2, 2, 2, 2]), (1000112132424353545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 5, 3, 5, 4, 5]), (100011313232323, [0, 0, 0, 1, 1, 3, 1, 3, 2, 3, 2, 3, 2, 3]),
  (10001111111, [0, 0, 0, 1, 1, 1, 1, 1, 1, 1]), (10001121423243434, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4]), (100021213132323, [0, 0, 0, 2, 1, 2, 1, 3, 1, 3, 2, 3, 2, 3]), (1000212121222, [0, 0, 0, 2, 1, 2, 1, 2, 1, 2, 2, 2]),
  (100011213232323, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 3, 2, 3]), (1000112132425343545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5]), (10004121314232434, [0, 0, 0, 4, 1, 2, 1, 3, 1, 4, 2, 3, 2, 4, 3, 4]), (10001121324243434, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 4]),
  (100031213132323, [0, 0, 0, 3, 1, 2, 1, 3, 1, 3, 2, 3, 2, 3]), (1000212121212, [0, 0, 0, 2, 1, 2, 1, 2, 1, 2, 1, 2]), (101020213132233, [0, 1, 0, 2, 0, 2, 1, 3, 1, 3, 2, 2, 3, 3]), (1010102112222, [0, 1, 0, 1, 0, 2, 1, 1, 2, 2, 2, 2]),
  (10101021223343444, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 4]), (1000102111222, [0, 0, 0, 1, 0, 2, 1, 1, 1, 2, 2, 2]), (102020212131333, [0, 2, 0, 2, 0, 2, 1, 2, 1, 3, 1, 3, 3, 3]), (1000101121222, [0, 0, 0, 1, 0, 1, 1, 2, 1, 2, 2, 2]),
  (10000011111, [0, 0, 0, 0, 0, 1, 1, 1, 1, 1]), (101010212233333, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 3, 3, 3]), (1010102122334354545, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 5, 4, 5]), (101020312132233, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 2, 3, 3]),
  (101010213222333, [0, 1, 0, 1, 0, 2, 1, 3, 2, 2, 2, 3, 3, 3]), (1010101122222, [0, 1, 0, 1, 0, 1, 1, 2, 2, 2, 2, 2]), (10101021224343434, [0, 1, 0, 1, 0, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4]), (101010212232333, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 2, 3, 3, 3]),
  (102020213131323, [0, 2, 0, 2, 0, 2, 1, 3, 1, 3, 1, 3, 2, 3]), (10101021323243444, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 4]), (10101021423233444, [0, 1, 0, 1, 0, 2, 1, 4, 2, 3, 2, 3, 3, 4, 4, 4]), (10001011111, [0, 0, 0, 1, 0, 1, 1, 1, 1, 1]),
  (1010202111222, [0, 1, 0, 2, 0, 2, 1, 1, 1, 2, 2, 2]), (10101041423232434, [0, 1, 0, 1, 0, 4, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4]), (1020202111212, [0, 2, 0, 2, 0, 2, 1, 1, 1, 2, 1, 2]), (101020212132333, [0, 1, 0, 2, 0, 2, 1, 2, 1, 3, 2, 3, 3, 3]),
  (1010102132324354545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5]), (1000102121212, [0, 0, 0, 1, 0, 2, 1, 2, 1, 2, 1, 2]), (10102031213243444, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 4, 3, 4, 4, 4]), (102020312121333, [0, 2, 0, 2, 0, 3, 1, 2, 1, 2, 1, 3, 3, 3]),
  (1010102132424353545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 4, 3, 5, 3, 5, 4, 5]), (1010102122222, [0, 1, 0, 1, 0, 2, 1, 2, 2, 2, 2, 2]), (101010213232333, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 3, 3, 3]), (101010313232323, [0, 1, 0, 1, 0, 3, 1, 3, 2, 3, 2, 3, 2, 3]),
  (10001010111, [0, 0, 0, 1, 0, 1, 0, 1, 1, 1]), (10101021423243434, [0, 1, 0, 1, 0, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4]), (101010213232323, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 3, 2, 3]), (1010102132425343545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5]),
  (10101021324243434, [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 4]), (1010102121222, [0, 1, 0, 1, 0, 2, 1, 2, 1, 2, 2, 2]), (101020312132333, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 3, 3, 3]), (102020312131323, [0, 2, 0, 2, 0, 3, 1, 2, 1, 3, 1, 3, 2, 3]),
  (101020213132323, [0, 1, 0, 2, 0, 2, 1, 3, 1, 3, 2, 3, 2, 3]), (100000000, [0, 0, 0, 0, 0, 0, 0, 0]), (10102031214243434, [0, 1, 0, 2, 0, 3, 1, 2, 1, 4, 2, 4, 3, 4, 3, 4]), (10101011111, [0, 1, 0, 1, 0, 1, 1, 1, 1, 1]),
  (1010202121222, [0, 1, 0, 2, 0, 2, 1, 2, 1, 2, 2, 2]), (10101010111, [0, 1, 0, 1, 0, 1, 0, 1, 1, 1]), (1020202121212, [0, 2, 0, 2, 0, 2, 1, 2, 1, 2, 1, 2]), (1010203121425343545, [0, 1, 0, 2, 0, 3, 1, 2, 1, 4, 2, 5, 3, 4, 3, 5, 4, 5]),
  (101020313132323, [0, 1, 0, 2, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3]), (1010202121212, [0, 1, 0, 2, 0, 2, 1, 2, 1, 2, 1, 2]), (10101010101, [0, 1, 0, 1, 0, 1, 0, 1, 0, 1]), (1010102021212, [0, 1, 0, 1, 0, 2, 0, 2, 1, 2, 1, 2]),
  (101020312132323, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 3, 2, 3]),
  (10102041314232434, [0, 1, 0, 2, 0, 4, 1, 3, 1, 4, 2, 3, 2, 4, 3, 4]),
  (1010203141524253435, [0, 1, 0, 2, 0, 3, 1, 4, 1, 5, 2, 4, 2, 5, 3, 4, 3, 5])
]
/-- Existence of all three integral certificates on the same input. -/
def Verified (d : ℕ × List ℕ) :=
  ∃ (r : Row) (w : Witness), r.tag = d.1 ∧ w.tails = d.2 ∧ check r = true ∧
    checkMatrix r w = true ∧ (shortMax r && shortMin r) = true
theorem recordCount : ids.length = 111 ∧ (ids.map Prod.fst).Nodup ∧ (ids.map (fun d => d.2.length / 2)).sum = 804 := by sorry
end Kemeny.Four
end CheckedRowsSource
noncomputable section TraceRowsSource
namespace Kemeny.Trace
open Bounds Four
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
/-- A row identifier with its counts of augmentations and segments. -/
abbrev Entry := (ℕ × List ℕ) × ℕ × ℕ
/-- The complete ordered list of trace identifiers and counts. -/
def records : List Entry := [
  ((1000112132234354455, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 4, 5, 5]), 1, 1), ((10001121422333444, [0, 0, 0, 1, 1, 2, 1, 4, 2, 2, 3, 3, 3, 4, 4, 4]), 2, 2), ((1000112122334354455, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 4, 5, 5]), 2, 2), ((100021113222333, [0, 0, 0, 2, 1, 1, 1, 3, 2, 2, 2, 3, 3, 3]), 2, 1),
  ((10004111422243334, [0, 0, 0, 4, 1, 1, 1, 4, 2, 2, 2, 4, 3, 3, 3, 4]), 1, 1), ((10001121224333444, [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 3, 3, 4, 4, 4]), 3, 1), ((1000112122334344555, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 5, 5, 5]), 2, 1), ((100031113222333, [0, 0, 0, 3, 1, 1, 1, 3, 2, 2, 2, 3, 3, 3]), 2, 1),
  ((10001141422243334, [0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 4, 3, 3, 3, 4]), 2, 2), ((1000112132324354455, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 4, 5, 5]), 2, 1), ((10001141422233434, [0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 3, 3, 4, 3, 4]), 2, 1), ((100011313222333, [0, 0, 0, 1, 1, 3, 1, 3, 2, 2, 2, 3, 3, 3]), 3, 2),
  ((1000211122222, [0, 0, 0, 2, 1, 1, 1, 2, 2, 2, 2, 2]), 2, 1), ((100021113232323, [0, 0, 0, 2, 1, 1, 1, 3, 2, 3, 2, 3, 2, 3]), 2, 1), ((1000112132324344555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 5, 5, 5]), 3, 1), ((10001121424243334, [0, 0, 0, 1, 1, 2, 1, 4, 2, 4, 2, 4, 3, 3, 3, 4]), 3, 2),
  ((100031113232323, [0, 0, 0, 3, 1, 1, 1, 3, 2, 3, 2, 3, 2, 3]), 2, 1), ((10001121423243344, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 4, 3, 3, 4, 4]), 2, 2), ((1000112132424343555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 5, 5, 5]), 3, 1), ((10001121322343444, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 4, 4, 4]), 2, 2),
  ((100021112232333, [0, 0, 0, 2, 1, 1, 1, 2, 2, 3, 2, 3, 3, 3]), 2, 2), ((10004111423232434, [0, 0, 0, 4, 1, 1, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4]), 2, 1), ((100011213223333, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 3, 3, 3]), 1, 2), ((1000112132234354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 5, 4, 5]), 2, 3),
  ((10001121422343434, [0, 0, 0, 1, 1, 2, 1, 4, 2, 2, 3, 4, 3, 4, 3, 4]), 1, 3), ((100021213132233, [0, 0, 0, 2, 1, 2, 1, 3, 1, 3, 2, 2, 3, 3]), 3, 2), ((10001121223343444, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 4]), 2, 2), ((1000111122222, [0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2]), 2, 2),
  ((10004121213233444, [0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 3, 3, 4, 4, 4]), 3, 3), ((100011212233333, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 3, 3, 3]), 2, 2), ((1000112122334354545, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 5, 4, 5]), 2, 3), ((100021313132223, [0, 0, 0, 2, 1, 3, 1, 3, 1, 3, 2, 2, 2, 3]), 1, 4),
  ((10001121224343434, [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4]), 2, 3), ((100011212232333, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 3]), 2, 2), ((1000211121222, [0, 0, 0, 2, 1, 1, 1, 2, 1, 2, 2, 2]), 2, 2), ((100011213222333, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 2, 3, 3, 3]), 1, 2),
  ((10001121323243444, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 4]), 3, 2), ((100021212132333, [0, 0, 0, 2, 1, 2, 1, 2, 1, 3, 2, 3, 3, 3]), 2, 2), ((10001141423232434, [0, 0, 0, 1, 1, 4, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4]), 2, 3), ((10001121423233444, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 3, 3, 4, 4, 4]), 1, 4),
  ((100031212132333, [0, 0, 0, 3, 1, 2, 1, 2, 1, 3, 2, 3, 3, 3]), 1, 4), ((1000112132324354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5]), 3, 3), ((10004121213243434, [0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 4, 3, 4, 3, 4]), 2, 3), ((1000112121222, [0, 0, 0, 1, 1, 2, 1, 2, 1, 2, 2, 2]), 2, 2),
  ((100011213232333, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 3, 3, 3]), 3, 2), ((1000112122222, [0, 0, 0, 1, 1, 2, 1, 2, 2, 2, 2, 2]), 2, 2), ((1000112132424353545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 5, 3, 5, 4, 5]), 1, 3), ((100011313232323, [0, 0, 0, 1, 1, 3, 1, 3, 2, 3, 2, 3, 2, 3]), 2, 3),
  ((10001111111, [0, 0, 0, 1, 1, 1, 1, 1, 1, 1]), 1, 2), ((10001121423243434, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4]), 3, 3), ((100021213132323, [0, 0, 0, 2, 1, 2, 1, 3, 1, 3, 2, 3, 2, 3]), 2, 3), ((1000212121222, [0, 0, 0, 2, 1, 2, 1, 2, 1, 2, 2, 2]), 1, 4),
  ((100011213232323, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 3, 2, 3]), 2, 3), ((1000112132425343545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5]), 3, 2), ((10004121314232434, [0, 0, 0, 4, 1, 2, 1, 3, 1, 4, 2, 3, 2, 4, 3, 4]), 2, 2), ((10001121324243434, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 4]), 1, 3),
  ((100031213132323, [0, 0, 0, 3, 1, 2, 1, 3, 1, 3, 2, 3, 2, 3]), 1, 3), ((1000212121212, [0, 0, 0, 2, 1, 2, 1, 2, 1, 2, 1, 2]), 1, 3), ((101020213132233, [0, 1, 0, 2, 0, 2, 1, 3, 1, 3, 2, 2, 3, 3]), 2, 1), ((1010102112222, [0, 1, 0, 1, 0, 2, 1, 1, 2, 2, 2, 2]), 2, 2),
  ((10101021223343444, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 4]), 2, 3), ((1000102111222, [0, 0, 0, 1, 0, 2, 1, 1, 1, 2, 2, 2]), 1, 1), ((102020212131333, [0, 2, 0, 2, 0, 2, 1, 2, 1, 3, 1, 3, 3, 3]), 2, 3), ((1000101121222, [0, 0, 0, 1, 0, 1, 1, 2, 1, 2, 2, 2]), 1, 1),
  ((10000011111, [0, 0, 0, 0, 0, 1, 1, 1, 1, 1]), 1, 1), ((101010212233333, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 3, 3, 3]), 2, 3), ((1010102122334354545, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 5, 4, 5]), 2, 2), ((101020312132233, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 2, 3, 3]), 2, 1),
  ((101010213222333, [0, 1, 0, 1, 0, 2, 1, 3, 2, 2, 2, 3, 3, 3]), 1, 3), ((1010101122222, [0, 1, 0, 1, 0, 1, 1, 2, 2, 2, 2, 2]), 1, 3), ((10101021224343434, [0, 1, 0, 1, 0, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4]), 2, 3), ((101010212232333, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 2, 3, 3, 3]), 1, 3),
  ((102020213131323, [0, 2, 0, 2, 0, 2, 1, 3, 1, 3, 1, 3, 2, 3]), 1, 2), ((10101021323243444, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 4]), 2, 3), ((10101021423233444, [0, 1, 0, 1, 0, 2, 1, 4, 2, 3, 2, 3, 3, 4, 4, 4]), 1, 3), ((10001011111, [0, 0, 0, 1, 0, 1, 1, 1, 1, 1]), 1, 2),
  ((1010202111222, [0, 1, 0, 2, 0, 2, 1, 1, 1, 2, 2, 2]), 2, 2), ((10101041423232434, [0, 1, 0, 1, 0, 4, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4]), 1, 2), ((1020202111212, [0, 2, 0, 2, 0, 2, 1, 1, 1, 2, 1, 2]), 1, 3), ((101020212132333, [0, 1, 0, 2, 0, 2, 1, 2, 1, 3, 2, 3, 3, 3]), 2, 3),
  ((1010102132324354545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5]), 2, 2), ((1000102121212, [0, 0, 0, 1, 0, 2, 1, 2, 1, 2, 1, 2]), 1, 3), ((10102031213243444, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 4, 3, 4, 4, 4]), 1, 3), ((102020312121333, [0, 2, 0, 2, 0, 3, 1, 2, 1, 2, 1, 3, 3, 3]), 1, 3),
  ((1010102132424353545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 4, 3, 5, 3, 5, 4, 5]), 1, 2), ((1010102122222, [0, 1, 0, 1, 0, 2, 1, 2, 2, 2, 2, 2]), 1, 3), ((101010213232333, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 3, 3, 3]), 2, 3), ((101010313232323, [0, 1, 0, 1, 0, 3, 1, 3, 2, 3, 2, 3, 2, 3]), 1, 4),
  ((10001010111, [0, 0, 0, 1, 0, 1, 0, 1, 1, 1]), 1, 1), ((10101021423243434, [0, 1, 0, 1, 0, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4]), 2, 4), ((101010213232323, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 3, 2, 3]), 1, 4), ((1010102132425343545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5]), 1, 4),
  ((10101021324243434, [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 4]), 1, 4), ((1010102121222, [0, 1, 0, 1, 0, 2, 1, 2, 1, 2, 2, 2]), 1, 3), ((101020312132333, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 3, 3, 3]), 1, 2), ((102020312131323, [0, 2, 0, 2, 0, 3, 1, 2, 1, 3, 1, 3, 2, 3]), 2, 2),
  ((101020213132323, [0, 1, 0, 2, 0, 2, 1, 3, 1, 3, 2, 3, 2, 3]), 1, 4), ((100000000, [0, 0, 0, 0, 0, 0, 0, 0]), 0, 1), ((10102031214243434, [0, 1, 0, 2, 0, 3, 1, 2, 1, 4, 2, 4, 3, 4, 3, 4]), 1, 4), ((10101011111, [0, 1, 0, 1, 0, 1, 1, 1, 1, 1]), 0, 3),
  ((1010202121222, [0, 1, 0, 2, 0, 2, 1, 2, 1, 2, 2, 2]), 1, 3), ((10101010111, [0, 1, 0, 1, 0, 1, 0, 1, 1, 1]), 0, 3), ((1020202121212, [0, 2, 0, 2, 0, 2, 1, 2, 1, 2, 1, 2]), 0, 2), ((1010203121425343545, [0, 1, 0, 2, 0, 3, 1, 2, 1, 4, 2, 5, 3, 4, 3, 5, 4, 5]), 1, 1),
  ((101020313132323, [0, 1, 0, 2, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3]), 1, 3), ((1010202121212, [0, 1, 0, 2, 0, 2, 1, 2, 1, 2, 1, 2]), 1, 4), ((10101010101, [0, 1, 0, 1, 0, 1, 0, 1, 0, 1]), 0, 2), ((1010102021212, [0, 1, 0, 1, 0, 2, 0, 2, 1, 2, 1, 2]), 0, 2),
  ((101020312132323, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 3, 2, 3]), 0, 4),
  ((10102041314232434, [0, 1, 0, 2, 0, 4, 1, 3, 1, 4, 2, 3, 2, 4, 3, 4]), 0, 2),
  ((1010203141524253435, [0, 1, 0, 2, 0, 3, 1, 4, 1, 5, 2, 4, 2, 5, 3, 4, 3, 5]), 0, 1)
]
/-- All numeric checks and both trace witnesses for one row. -/
def Valid (d : Entry) :=
  ∃ (r : Row) (w : Witness), r.tag = d.1.1 ∧ w.tails = d.1.2 ∧ check r = true ∧
    checkMatrix r w = true ∧ (shortMax r && shortMin r) = true ∧ verified r d.2.1 d.2.2
theorem alignment : records.map Prod.fst = ids := by sorry
theorem histogram : (List.range 4).map (fun k => (records.map (fun d => d.2.1)).count k) = [9,43,47,12] ∧ (∀ d ∈ records, d.2.1 ≤ 3 ∧ 1 ≤ d.2.2 ∧ d.2.2 ≤ 4) := by sorry
theorem checkedTraces : ∀ d ∈ records, Valid d := by sorry
end Kemeny.Trace
end TraceRowsSource
noncomputable section TraceStatSource
namespace Kemeny.Trace
open Bounds Four
theorem statistics (d : Entry) (hd : d ∈ records) :
    ∃ (r : Row) (w : Witness) (hw : checkMatrix r w = true) (hc : (model r w).Connected),
      r.tag = d.1.1 ∧ w.tails = d.1.2 ∧ check r = true ∧ Nonempty (E r) ∧
      (∀ e : E r, let D := network hw hc e
                  D.Solves (D.run d.2.1).u ∧ ∀ j < d.2.1, ¬ D.Solves (D.run j).u) ∧
      ∃ (a : Knot) (xs : List Knot), time a = 0 ∧ xs.length = d.2.2 ∧ xs.length ≤ 4 ∧
        segments r w a xs := by sorry
end Kemeny.Trace
end TraceStatSource
