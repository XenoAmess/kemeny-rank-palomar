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
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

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
theorem curvature (y : ι → ℝ) (hy : ∑ i, y i = 0) : ∑ i, y i ^ 2 ≤ 3 * (-form (H F) y) := by sorry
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

noncomputable section RationalSource
namespace Kemeny
open FirstHit
section Descent
variable {I J : Type*}
end Descent
namespace DartGraph
variable {D V : Type*} [Fintype D] [DecidableEq D] [DecidableEq V] (G : DartGraph D V)
/-- Rational entries of the nonbacktracking matrix. -/
def kernelQ (i j : D) : ℚ :=
  if j ∈ (G.outgoing (G.tail (G.rev i))).erase (G.rev i) then
    1 / ((G.degree (G.tail (G.rev i)) : ℚ) - 1)
  else 0
/-- Rational entries of identity minus transition plus uniform projection. -/
def centeredQ (i j : D) : ℚ :=
  (if i = j then 1 else 0) - G.kernelQ i j + 1 / (Fintype.card D : ℚ)
end DartGraph
namespace Doubling
variable {ι : Type*} [DecidableEq ι]
/-- The unsymmetrized rational length coefficient. -/
def rawQ (B : Dart ι → Dart ι → ℚ) (i j : ι) : ℚ :=
  2 * (∑ a : Bool, B (i, a) (i, a)) - (∑ a : Bool, ∑ c : Bool, B (i, a) (j, c)) +
    if i = j then 1 else 0
/-- The symmetric rational length coefficient. -/
def HQ (B : Dart ι → Dart ι → ℚ) (i j : ι) : ℚ := (rawQ B i j + rawQ B j i) / 2
variable [Fintype ι] {V : Type*} [DecidableEq V]
end Doubling
end Kemeny
end RationalSource

noncomputable section MinimumSource
namespace Kemeny.Offsets
variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K]
variable {H : ι → ι → K} {b x y z : ι → ℤ} {m : ℕ}
/-- An admissible integer vector with least value. -/
def minimizes (H : ι → ι → K) (b : ι → ℤ) (m : ℕ) (l : ι → ℤ) : Prop :=
  admissible b m l ∧ ∀ l', admissible b m l' → form H (liftInt l) ≤ form H (liftInt l')
variable [IsStrictOrderedRing K]
end Kemeny.Offsets
end MinimumSource

noncomputable section CoreOptSource
namespace Kemeny
open Doubling Offsets Support
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [DecidableEq V]
variable (G : DartGraph (Dart ι) V) (hd : G.MinThree) (hc : G.Connected)
/-- The expansion with unit length on every dart. -/
def unitExpansion := G.expansion hd (fun _ => 1) (fun _ => Nat.one_pos)
end Kemeny
end CoreOptSource

noncomputable section BridgeSource
namespace Kemeny.Doubling
open FirstHit
variable {ι V : Type*} (G : DartGraph (Dart ι) V)
/-- A vertex cut whose sole crossing edge is the marked edge. -/
def Bridge (e : ι) : Prop :=
  ∃ S : Set V, G.tail (e, false) ∈ S ∧ G.tail (e, true) ∉ S ∧
    ∀ d, d.1 ≠ e → (G.tail d ∈ S ↔ G.tail (G.rev d) ∈ S)
/-- An endpoint path avoiding both darts of the marked edge. -/
def Bypass (e : ι) : Prop :=
  Relation.ReflTransGen
    (fun v w => ∃ d : Dart ι, d.1 ≠ e ∧ G.tail d = v ∧ G.tail (G.rev d) = w)
    (G.tail (e, false)) (G.tail (e, true))
variable [Fintype ι] [DecidableEq ι] [DecidableEq V]
/-- Opposite unit loads on the two orientations of one edge. -/
def edgeCharge (e : ι) (d : Dart ι) : ℝ :=
  (if d = (e, false) then 1 else 0) - (if d = (e, true) then 1 else 0)
variable (hd : G.MinThree) (hc : G.Connected)
/-- The fundamental matrix applied to the signed edge load. -/
def potential (e : ι) : Dart ι → ℝ := act (G.fundamental hd hc) (edgeCharge e)
variable (hr : ∀ d, (G.rev d).1 = d.1)
include hr
theorem diag_eq_two_iff (e : ι) : H (G.fundamental hd hc) e e = 2 ↔ Bridge G e := by sorry
end Kemeny.Doubling
end BridgeSource

noncomputable section DiagonalSource
namespace Kemeny.Doubling
variable {ι V : Type*} (G : DartGraph (Dart ι) V)
variable [Fintype ι] [DecidableEq ι] [DecidableEq V]
variable (hd : G.MinThree) (hc : G.Connected) (hr : ∀ d, (G.rev d).1 = d.1)
/-- The mean of the two endpoint weights. -/
def resistance (d : Dart ι) : ℝ := (G.weight d + G.weight (G.rev d)) / 2
include hr
/-- Potential drop along a dart divided by edge resistance. -/
def current (U : V → ℝ) (d : Dart ι) : ℝ :=
  (U (G.tail d) - U (G.tail (G.rev d))) / resistance G d
/-- Kirchhoff balance for a unit transfer between the endpoints. -/
def UnitPotential (e : ι) (U : V → ℝ) : Prop :=
  ∀ v, ∑ d ∈ G.outgoing v, current G U d = ∑ d ∈ G.outgoing v, edgeCharge e d
/-- The outgoing mean dart potential scaled by the marked resistance. -/
def vertexPotential (e : ι) (v : V) : ℝ :=
  resistance G (e, false) * G.mean (potential G hd hc e) v
omit hr
/-- An endpoint voltage drop for unit current. -/
def EffectiveResistance (e : ι) (R : ℝ) : Prop :=
  ∃ U : V → ℝ, UnitPotential G e U ∧
    R = U (G.tail (e, false)) - U (G.tail (e, true))
include hr
theorem diag_le_five (e : ι) : H (G.fundamental hd hc) e e ≤ 5 := by sorry
end Kemeny.Doubling
end DiagonalSource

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

noncomputable section TransferSource
namespace Kemeny.Transfer
open Offsets
variable {ι K : Type*} [Fintype ι] [DecidableEq ι]
/-- A unit increase at the receiver and decrease at the donor. -/
def direction [One K] [Zero K] [Sub K] (e f i : ι) : K :=
  (if i = f then 1 else 0) - (if i = e then 1 else 0)
/-- The new length vector after a unit transfer. -/
def move [AddCommGroup K] [One K] (x : ι → K) (e f i : ι) : K :=
  x i + direction e f i
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-- Total mass times the diagonal pairing plus half the resistance quadratic. -/
def Q (h : ι → K) (R : ι → ι → K) (x : ι → K) : K :=
  (∑ i, x i) * dot h x + form R x / 2
variable {R : ι → ι → K} {h x : ι → K} {e f : ι}
variable (hsym : ∀ i j, R i j = R j i) (hdiag : ∀ i, R i i = 0)
include hsym hdiag
variable {S : Finset ι}
variable (hout : ∀ j, j ∉ S → R f j - R e j = R f e)
variable (hin : ∀ j ∈ S, -R f e ≤ R f j - R e j)
include hout hin in
theorem transfer_nat (x : ι → ℕ) (heS : e ∉ S) (hfS : f ∈ S) (he : 2 ≤ x e)
    (hside : 2 * (∑ j ∈ S, x j) + x e ≤ ∑ j, x j) (hh : h e ≤ h f) (hpos : 0 < R f e) :
    let m : K := ↑(∑ j, x j)
    let s : K := ↑(∑ j ∈ S, x j)
    ∃ y : ι → ℕ,
      (∑ j, y j) = (∑ j, x j) ∧ y e = x e - 1 ∧ y f = x f + 1 ∧
      (∀ i, i ≠ e → i ≠ f → y i = x i) ∧ (∀ i, 0 < x i → 0 < y i) ∧
      0 < m * (h f - h e) + (m - 2 * s - 1) * R f e ∧
      m * (h f - h e) + (m - 2 * s - 1) * R f e ≤
        Q h R (fun i => (y i : K)) - Q h R (fun i => (x i : K)) := by sorry
omit hsym hdiag
include hsym hdiag hout hin in
theorem maximizing_donor {H : ι → ι → K} (hrep : ∀ i j, 2 * H i j = h i + h j + R i j) {b l : ι → ℤ} {m : ℕ} (hmax : maximizes H b m l) (hb : ∀ i, 0 ≤ b i) (hbe : b e = 1) (heS : e ∉ S) (hfS : f ∈ S) (hside : 2 * (∑ i ∈ S, l i) + l e ≤ (m : ℤ)) (hh : h e ≤ h f) (hpos : 0 < R f e) : l e = 1 := by sorry
end Kemeny.Transfer
end TransferSource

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
include hr in
theorem full_form :
    ∃ (rv : ι → ℝ) (R : ι → ι → ℝ),
      (∀ e, EffectiveResistance G e (rv e)) ∧
      (∀ e f, EdgeOhms G e f (R e f)) ∧
      let h := fun e => 2 + 1 / resistance G (e,false) - rv e / resistance G (e,false)^2
      let M := H (G.fundamental hd hc)
      (∀ e f, M e f = (h e + h f + R e f)/2) ∧
      (∀ x, form M x = Transfer.Q h R x) := by sorry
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
theorem step_mem (i : ι) : i ∈ S.step.removed ↔ i ∈ S.removed ∨ D.p S.u i < 0 := by sorry
end State
variable (D)
/-- The iterate after a given number of simultaneous updates. -/
noncomputable def run : ℕ → D.State
  | 0 => D.initial
  | n + 1 => (run n).step
/-- Nonnegative complementary potential and residual for the initial load. -/
def Solves (u : ι → K) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ D.p u i) ∧ ∀ i, u i * D.p u i = 0
theorem support_bound {n : ℕ} (h : ∀ j < n, ∃ i, D.p (D.run j).u i < 0) : n ≤ (D.run n).removed.card := by sorry
theorem terminal : D.Solves (D.run (Fintype.card ι - 1)).u ∧ ∀ v, D.Solves v → v = (D.run (Fintype.card ι - 1)).u := by sorry
/-- A complementary solution with both unknowns specified for an arbitrary load. -/
structure Pair (f u p : ι → K) : Prop where
  potential : ∀ i, 0 ≤ u i
  residual : ∀ i, 0 ≤ p i
  equation : ∀ i, p i = f i + D.L u i
  complementary : ∀ i, u i * p i = 0
variable {D} {f g u v p q : ι → K}
/-- A signed affine load as a function of the lower-bound parameter. -/
def load (ρ b : ι → K) (t : K) (i : ι) : K := ρ i - t * b i
theorem Pair.nested {ρ b : ι → K} {s t : K} (hs : D.Pair (load ρ b s) u p) (ht : D.Pair (load ρ b t) v q) (hb : ∀ i, 0 < b i) (hst : s < t) (hm : 0 < ∑ i, load ρ b s i) : (∀ i, u i ≤ v i) ∧ (∀ i, q i ≤ p i) ∧ (∀ i, 0 < q i → 0 < p i ∧ q i < p i ∧ (t - s) * b i ≤ p i - q i) ∧ (∀ i, p i = 0 → q i = 0) ∧ ∀ i, 0 < u i → 0 < v i := by sorry
/-- An affine interpolation of two vectors. -/
def blend (r : K) (x y : ι → K) (i : ι) : K := (1 - r) * x i + r * y i
theorem exists_pair (D : Data ι K) (f : ι → K) (hf : 0 < ∑ i, f i) : ∃ u p, D.Pair f u p := by sorry
end Data
end Kemeny.Obstacle
end ObstacleSource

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
theorem coefficient (u : ι → ℝ) (i : ι) : laplacian G u i = dot u (laplacian G (basis i)) := by sorry
theorem symm (i j : ι) : conductance G i j = conductance G j i := by sorry
include hd in
theorem nonneg (i j : ι) : 0 ≤ conductance G i j := by sorry
theorem formula (u : ι → ℝ) (i : ι) : laplacian G u i = ∑ j, conductance G i j * (u i - u j) := by sorry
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
include hd hc hr in
theorem column (e : ι) (x : ι → ℝ) (hx : ∑ i, x i = 1) (i : ι) :
    let M := H (G.fundamental hd hc)
    laplacian G (action M x) i = loadAt G M e i - x i := by sorry
end Kemeny.LineNetwork
end LineNetworkSource

noncomputable section BridgeRuleSource
namespace Kemeny.BridgeRule
open Doubling Resistance Reduction Offsets Obstacle LineNetwork
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
/-- A nonempty part isolated from the other indices by deletion of one node. -/
def Side (D : Data ι ℝ) (e : ι) (S : Finset ι) : Prop :=
  e ∉ S ∧ S.Nonempty ∧ ∀ i, i ≠ e → i ∉ S → ∀ j ∈ S, D.w i j = 0
theorem voltages {D : Data ι ℝ} {e f : ι} {S : Finset ι} (sep : Side D e S) (hf : f ∈ S) {u : ι → ℝ} (he : u e = 0) (hu : D.L u = inject f e) : 0 < u f ∧ (∀ i, u i ≤ u f) ∧ (∀ i, i ∉ S → u i = 0) := by sorry
variable (G : DartGraph (Dart ι) V) (hd : G.MinThree) (hc : G.Connected)
  (hr : ∀ i, (G.rev i).1 = i.1)
include hd in
theorem another (e : ι) (b : Bool) : ∃ d, d ∈ G.outgoing (G.tail (e,b)) ∧ d.1 ≠ e := by sorry
include hd in
theorem separate (i j : ι) (hne : i ≠ j) (h : ∀ a b, G.tail (i,a) ≠ G.tail (j,b)) : conductance G i j = 0 := by sorry
include hd hc hr in
theorem light (e : ι) (he : Bridge G e) (l : ι → ℤ) : ∃ S, Side (data G hd hc hr e) e S ∧ 2 * (∑ i ∈ S, l i) + l e ≤ ∑ i, l i := by sorry
include hd hc hr in
theorem optimal {b l : ι → ℤ} {m : ℕ} (e : ι) (he : Bridge G e) (hb : ∀ i, 0 ≤ b i) (hbe : b e = 1) (opt : maximizes (H (G.fundamental hd hc)) b m l) : l e = 1 := by sorry
end Kemeny.BridgeRule
end BridgeRuleSource

noncomputable section PathLinkSource
namespace Kemeny.PathLink
open Doubling Resistance Reduction Offsets Obstacle Obstacle.Data LineNetwork Radius
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
variable (G : DartGraph (Dart ι) V) (hd : G.MinThree) (hc : G.Connected)
  (hr : ∀ i, (G.rev i).1 = i.1)
include hd hc hr in
theorem bridge {B l : ι → ℤ} {m : ℕ} (e : ι) (he : Bridge G e) (hb : ∀ i, 0 < B i) (hbe : B e = 1) (opt : maximizesKemeny (unitExpansion G hd) hb m l) : l e = 1 := by sorry
include hd hc hr in
theorem pair_iff_best (e : ι) (x b : ι → ℝ) (t : ℝ) :
    let D := data G hd hc hr e
    let M := H (G.fundamental hd hc)
    Best M (fun i => t*b i) 1 x ↔
      ∃ u, D.Pair (load D.a b t) u (fun i => x i - t*b i) := by sorry
include hd hc hr in
theorem nested (e : ι) (x y b : ι → ℝ) (s t : ℝ) (hst : s < t) (hb : ∀ i, 0 < b i) (ht : t * ∑ i, b i ≤ 1) (hx : Best (H (G.fundamental hd hc)) (fun i => s*b i) 1 x) (hy : Best (H (G.fundamental hd hc)) (fun i => t*b i) 1 y) : ∀ i, y i - t*b i ≤ x i - s*b i := by sorry
omit [DecidableEq ι] in
theorem scale {x b : ι → ℝ} {m : ℝ} (hm : 0 < m) {M : ι → ι → ℝ} (opt : Best M (fun i => 1 / m * b i) 1 x) : Best M b m (fun i => m * x i) := by sorry
end Kemeny.PathLink
end PathLinkSource

noncomputable section GroundSource
namespace Kemeny.Ground
open Doubling Resistance Reduction Offsets
variable {ι V : Type*} [Fintype ι] [DecidableEq V]
variable (G : DartGraph (Dart ι) V) (hd : G.MinThree) (hc : G.Connected)
  (hr : ∀ i, (G.rev i).1 = i.1)
/-- The vertex potential paired with the divergence of the first argument. -/
def work (U W : V → ℝ) : ℝ := ∑ d, W (G.tail d) * current G U d
theorem linear (U V' W : V → ℝ) (a b : ℝ) : work G (fun i => a * U i + b * V' i) W = a * work G U W + b * work G V' W := by sorry
theorem reciprocity (U W : V → ℝ) : work G U W = work G W U := by sorry
theorem divergence (U : V → ℝ) (a : V) : work G U (fun v => if v = a then 1 else 0) = ∑ d ∈ G.outgoing a, current G U d := by sorry
/-- Columns with zero ground value solving unit injection to ground. -/
structure Inverse (g : V) (Z : V → V → ℝ) : Prop where
  zero : ∀ i, Z i g = 0
  col : ∀ i W, work G (Z i) W = W i - W g
variable {g : V} {Z : V → V → ℝ}
theorem Inverse.symm (h : Inverse G g Z) (i j : V) : Z i j = Z j i := by sorry
theorem Inverse.unique (h : Inverse G g Z) {Y : V → V → ℝ} (hy : Inverse G g Y) : Y = Z := by sorry
variable [DecidableEq ι]
include hd hc hr in
theorem exists_column (i j : Dart ι) : ∃ U, ∀ W, work G U W = W (G.tail i) - W (G.tail j) := by sorry
include hd hc hr in
theorem inverse_exists (hs : Function.Surjective G.tail) (g : V) : ∃! Z, Inverse G g Z := by sorry
theorem Inverse.endpoints (h : Inverse G g Z) (e : ι) :
    let a := G.tail (e,false)
    let b := G.tail (e,true)
    EffectiveResistance G e (Z a a + Z b b - 2 * Z a b) := by sorry
end Kemeny.Ground
end GroundSource

noncomputable section GramSource
namespace Kemeny.Gram
open Doubling Resistance Reduction Offsets Ground
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
variable (G : DartGraph (Dart ι) V) (hd : G.MinThree) (hc : G.Connected)
  (hr : ∀ i, (G.rev i).1 = i.1)
variable {g : V} (Z : V → V → ℝ)
/-- Weight of one endpoint in a column of W. -/
def share (e : ι) (b : Bool) := G.weight (e,!b) / (2 * resistance G (e,false))
/-- The direct resistance contribution at an edge node. -/
def direct (e : ι) := G.weight (e,false) * G.weight (e,true) / resistance G (e,false)
/-- Weighted average of two endpoint values, counted twice for a loop. -/
def average (e : ι) (U : V → ℝ) :=
  share G e false * U (G.tail (e,false)) + share G e true * U (G.tail (e,true))
/-- The response of the grounded inverse to the weighted endpoint source. -/
def col (e : ι) (i : V) :=
  share G e false * Z (G.tail (e,false)) i + share G e true * Z (G.tail (e,true)) i
/-- The matrix in equation (7), including the correction on the diagonal. -/
def B (e f : ι) := (if e=f then direct G e else 0) + 4 * average G e (col G Z f)
omit [DecidableEq ι] in
include hd hr in
theorem weights (e : ι) : share G e false + share G e true = 1 := by sorry
theorem symmetry (h : Inverse G g Z) (e f : ι) : B G Z e f = B G Z f e := by sorry
omit [DecidableEq ι] in
include hd hr in
theorem column_work (h : Inverse G g Z) (e : ι) (W : V → ℝ) : work G (col G Z e) W = average G e W - W g := by sorry
/-- Signed endpoint loads from an edge-to-edge unit transfer. -/
def injection (e f : ι) (d : Dart ι) := share G d.1 d.2 * inject e f d.1
theorem injection_work (e f : ι) (W : V → ℝ) : ∑ d : Dart ι, W (G.tail d) * injection G e f d = average G e W - average G f W := by sorry
/-- Grounded voltage for the signed endpoint loads in the rescaled vertex network. -/
def voltage (e f : ι) (i : V) := 4 * col G Z e i + (-4) * col G Z f i
/-- Current from an edge node to one of its ends. -/
def branch (e f : ι) (d : Dart ι) :=
  injection G e f d - current G (voltage G Z e f) d / 4
include hd hr in
theorem balance (h : Inverse G g Z) (e f : ι) (i : V) : ∑ d ∈ G.outgoing i, branch G Z e f d = 0 := by sorry
/-- Voltage induced by the difference of two Gram columns. -/
def drop (e f i : ι) := B G Z i e - B G Z i f
theorem eliminate (e f i : ι) : drop G Z e f i = direct G i * inject e f i + average G i (voltage G Z e f) := by sorry
include hd hr in
theorem node (e f : ι) (d : Dart ι) : drop G Z e f d.1 = voltage G Z e f (G.tail d) + 2 * G.weight d * branch G Z e f d := by sorry
include hd hr in
theorem mean_node (h : Inverse G g Z) (e f : ι) (d : Dart ι) : G.mean (duplicate (drop G Z e f)) (G.tail d) = voltage G Z e f (G.tail d) := by sorry
include hd hr in
theorem ohm (h : Inverse G g Z) (e f : ι) : laplacian G (drop G Z e f) = inject e f := by sorry
include hd hr in
theorem gram_resistance (h : Inverse G g Z) (e f : ι) : EdgeOhms G e f (B G Z e e + B G Z f f - 2 * B G Z e f) := by sorry
/-- Diagonal value reconstructed from the grounded inverse. -/
def diagonalEntry (e : ι) :=
  let a := G.tail (e,false)
  let b := G.tail (e,true)
  let r := resistance G (e,false)
  2 + 1/r - (Z a a + Z b b - 2 * Z a b)/r^2
include hd hc hr in
theorem entry (h : Inverse G g Z) (e f : ι) : H (G.fundamental hd hc) e f = (diagonalEntry G Z e + diagonalEntry G Z f + B G Z e e + B G Z f f - 2 * B G Z e f) / 2 := by sorry
end Kemeny.Gram
end GramSource

noncomputable section EntryCostSource
namespace Kemeny.EntryCost
open Doubling Gram Ground
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
variable (G : DartGraph (Dart ι) V) (hd : G.MinThree) (hc : G.Connected)
  (hr : ∀ i, (G.rev i).1 = i.1) (Z : V → V → ℝ)
/-- Evaluation by at most the indicated number of scalar operations from degrees and inverse entries. -/
inductive Cost : ℝ → ℕ → Prop
  | degree (v) : Cost (G.degree v) 0
  | read (i j) : Cost (Z i j) 0
  | zero (n) : Cost 0 n
  | one : Cost 1 0
  | two : Cost 2 0
  | four : Cost 4 0
  | add {x y n m} : Cost x n → Cost y m → Cost (x + y) (n+m+1)
  | sub {x y n m} : Cost x n → Cost y m → Cost (x - y) (n+m+1)
  | mul {x y n m} : Cost x n → Cost y m → Cost (x * y) (n+m+1)
  | div {x y n m} : Cost x n → Cost y m → y ≠ 0 → Cost (x / y) (n+m+1)
include hd hc hr in
theorem bounded {g : V} (h : Inverse G g Z) (e f : ι) : Cost G Z (H (G.fundamental hd hc) e f) 307 := by sorry
omit [DecidableEq ι] in
theorem singleton [Subsingleton V] {g : V} (h : Inverse G g Z) (i j : V) : Z i j = 0 := by sorry
end Kemeny.EntryCost
end EntryCostSource

noncomputable section SegmentsSource
namespace Kemeny.Segments
open Obstacle Obstacle.Data
variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {D : Data ι K} {b u p : ι → K} {s : K}
/-- Coordinates of zero slack. -/
def pins (p : ι → K) := Finset.univ.filter fun i => p i = 0
/-- An affine path evaluated at a displacement from its starting parameter. -/
def point (x v : ι → K) (d : K) (i : ι) := x i + d * v i
/-- One principal solve and the first new zero of the free residual. -/
structure Step (D : Data ι K) (b : ι → K) (p v r : ι → K) (d : K) : Prop where
  pos : 0 < d
  potential : ∀ i, 0 ≤ v i
  boundary : ∀ i, p i ≠ 0 → v i = 0
  solve : ∀ i, p i = 0 → D.L v i = b i
  rate : ∀ i, r i = D.L v i - b i
  slope : ∀ i, p i ≠ 0 → r i ≤ -b i
  valid : ∀ i, 0 ≤ point p r d i
  hit : ∃ i, 0 < p i ∧ point p r d i = 0
theorem next_step (D : Data ι K) (hb : ∀ i, 0 < b i) (hbase : ∀ i, 0 ≤ p i) (hp : ∃ i, 0 < p i) : ∃ v r d, Step D b p v r d := by sorry
variable {v r : ι → K} {d : K}
theorem Step.interval (st : Step D b p v r d) (hp : D.Pair (load D.a b s) u p) {t : K} (ht : 0 ≤ t) (ht' : t ≤ d) : D.Pair (load D.a b (s+t)) (point u v t) (point p r t) := by sorry
omit [IsStrictOrderedRing K] in
theorem Step.grows (st : Step D b p v r d) : pins p ⊂ pins (point p r d) := by sorry
theorem Step.first (st : Step D b p v r d) (hb : ∀ i, 0 < b i) {t : K} (ht : t < d) (i : ι) (hi : p i ≠ 0) : 0 < point p r t i := by sorry
/-- A sequence of steps ending with zero total slack. -/
def Trace (D : Data ι K) (b : ι → K) : ℕ → (ι → K) → Prop
  | 0,p => ∀ i, p i = 0
  | n+1,p => ∃ v r d, Step D b p v r d ∧ Trace D b n (point p r d)
theorem trace (D : Data ι K) (hb : ∀ i, 0 < b i) (hp : ∀ i, 0 ≤ p i) : ∃ n, Trace D b n p ∧ n + (pins p).card ≤ Fintype.card ι := by sorry
theorem path (D : Data ι K) (hb : ∀ i, 0 < b i) : ∃ j n, D.Solves (D.run j).u ∧ (∀ i < j, ∃ e, D.p (D.run i).u e < 0) ∧ Trace D b n (D.p (D.run j).u) ∧ 0 < n ∧ j ≤ (D.run j).removed.card ∧ (D.run j).removed ⊆ pins (D.p (D.run j).u) ∧ n + (pins (D.p (D.run j).u)).card ≤ Fintype.card ι ∧ j + n ≤ Fintype.card ι := by sorry
theorem covers {n : ℕ} (tr : Trace D b n p) (h : D.Pair (load D.a b s) u p) (z : K) (hs : s ≤ z) (hz : z * ∑ i, b i ≤ 1) (hb : 0 < ∑ i, b i) : ∃ w q, D.Pair (load D.a b z) w q := by sorry
end Kemeny.Segments
end SegmentsSource

noncomputable section RationalPathSource
namespace Kemeny.RationalPath
open Doubling Resistance Offsets Obstacle Obstacle.Data LineNetwork Radius Segments
variable {ι V : Type*} [Fintype ι]
/-- Coordinatewise embedding from rationals into reals. -/
def lift (p : ι → ℚ) (i : ι) : ℝ := p i
/-- Exact agreement of rational and real conductances and affine loads. -/
structure Model (D : Data ι ℝ) (A : Data ι ℚ) : Prop where
  coeff : ∀ i j, D.w i j = A.w i j
  rhs : ∀ i, D.a i = A.a i
variable {D : Data ι ℝ} {A : Data ι ℚ}
theorem Model.apply (m : Model D A) (x : ι → ℚ) (i : ι) : D.L (lift x) i = (A.L x i : ℝ) := by sorry
theorem Model.pair (m : Model D A) {u p : ι → ℚ} (h : A.Pair A.a u p) : D.Pair D.a (lift u) (lift p) := by sorry
theorem Model.step (m : Model D A) {p b v r : ι → ℚ} {d : ℚ} (st : Step A b p v r d) : Step D (lift b) (lift p) (lift v) (lift r) d := by sorry
theorem Model.trace (m : Model D A) {p b : ι → ℚ} {n : ℕ} (tr : Trace A b n p) : Trace D (lift b) n (lift p) := by sorry
theorem transport (D : Data ι ℝ) (w : ι → ι → ℚ) (a : ι → ℚ) (hw : ∀ i j, D.w i j = w i j) (ha : ∀ i, D.a i = a i) : ∃ A, Model D A := by sorry
variable [DecidableEq ι] [DecidableEq V]
variable (G : DartGraph (Dart ι) V) (hd : G.MinThree) (hc : G.Connected)
  (hr : ∀ i, (G.rev i).1 = i.1)
include hd hc hr in
theorem model (e : ι) : ∃ A, Model (data G hd hc hr e) A := by sorry
include hd hc hr in
theorem real_path_over_rat (e : ι) (b : ι → ℚ) (hb : ∀ i, 0 < b i) :
    let D := data G hd hc hr e
    ∃ (A : Data ι ℚ) (n : ℕ) (u p : ι → ℚ),
      Model D A ∧ A.Pair A.a u p ∧ Trace A b n p ∧ n ≤ Fintype.card ι ∧
      D.Pair D.a (lift u) (lift p) ∧ Trace D (lift b) n (lift p) ∧
      ∀ t : ℝ, 0 ≤ t → t * ∑ i, lift b i ≤ 1 →
        ∃ x, Best (H (G.fundamental hd hc)) (fun i => t * lift b i) 1 x := by sorry
end Kemeny.RationalPath
end RationalPathSource
