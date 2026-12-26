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
end Path
variable {a b c : D} {n : ℕ}
/-- Every vertex has degree at least two. -/
def MinTwo (G : DartGraph D V) := ∀ v, 2 ≤ G.degree v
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
theorem H_rational (G : DartGraph (ι × Bool) V) (hd : G.MinThree) (hconn : G.Connected) : ∃ A : ι → ι → ℚ, ∀ i j, H (G.fundamental hd hconn) i j = (A i j : ℝ) := by sorry
end Doubling
end Kemeny
end RationalSource
noncomputable section CoreCodeSource
namespace Kemeny.CoreCode
open Strand Doubling
variable {A V B W : Type} {G : DartGraph A V} {H : DartGraph B W}
/-- Reverse the dart bijection. -/
def invert (φ : Iso G H) : Iso H G where
  toDart := φ.toDart.symm
  rev i := by
    obtain ⟨a,rfl⟩ := φ.toDart.surjective i
    rw [← φ.rev,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  tails i j := by
    rw [φ.tails,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
/-- Compose two relabellings. -/
def join {T U : Type} {K : DartGraph T U} (φ : Iso G H) (ψ : Iso H K) : Iso G K where
  toDart := φ.toDart.trans ψ.toDart
  rev i := by simp only [Equiv.trans_apply,φ.rev,ψ.rev]
  tails i j := (φ.tails i j).trans (ψ.tails _ _)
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
instance finiteCodes (r : ℕ) : Fintype (Code r) := by
  classical
  exact Fintype.ofFinite _
instance nonemptyEdges (c : Code r) : Nonempty (Ed c) :=
  ⟨⟨0,c.prop.1⟩⟩
variable {I : Type} [Fintype I] [DecidableEq V] (C : DartGraph (Dart I) V)
/-- Record the outgoing dart fiber at each vertex. -/
def labels {k : ℕ} (σ : I ≃ Fin k) (d : Dart (Fin k)) : Finset (Dart (Fin k)) :=
  Finset.univ.filter (fun i => C.tail (σ.symm i.1,i.2) = C.tail (σ.symm d.1,d.2))
/-- Assign vertex labels by outgoing dart fibers. -/
def encodeIso {k : ℕ} (σ : I ≃ Fin k) (hr : ∀ d, C.rev d = (d.1,!d.2)) :
    Iso C (pairedCore (labels C σ)) where
  toDart := Equiv.prodCongr σ (Equiv.refl _)
  rev d := by rw [hr]; rfl
  tails i j := by
    let u := (σ i.1,i.2)
    let v := (σ j.1,j.2)
    change _ ↔ labels C σ u = labels C σ v
    constructor
    · intro e
      ext d
      simp [labels,u,v,e]
    · intro h
      have hu : u ∈ labels C σ u := by simp [labels]
      rw [h] at hu
      simpa [labels,u,v] using hu
variable [Fintype V]
variable [Fintype A] {P : DartGraph A V}
end Kemeny.CoreCode
end CoreCodeSource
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
noncomputable section ProfileSource
namespace Kemeny.Profile
open Strand CoreCode Doubling Offsets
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
end Kemeny.Profile
end ProfileSource
noncomputable section CatalogSource
namespace Kemeny.Catalog
open Strand CoreCode GraphK Doubling Offsets Profile FirstHit
variable {r m : ℕ} (c : Code r)
theorem mindeg : (gr c).MinThree := by sorry
theorem conn : (gr c).Connected := by sorry
/-- Fundamental matrix of the core chain. -/
def fund := (gr c).fundamental (mindeg c) (conn c)
/-- Real quadratic coefficient matrix on undirected edges. -/
def mat := H (fund c)
/-- Rational coefficients for the same quadratic form. -/
def rat := (H_rational (gr c) (mindeg c) (conn c)).choose
/-- Exact rational numerator for integer lengths. -/
def score (l : Ed c → ℤ) := form (rat c) (liftInt l)
variable {D V : Type} [Fintype D] [DecidableEq D] [DecidableEq V] {G : DartGraph D V}
/-- Numerator obtained directly from the original graph walk. -/
def num (G : DartGraph D V) (m : ℕ) (s : D) : ℝ := 2 * m * (value G s + 1/2)
end Kemeny.Catalog
end CatalogSource
noncomputable section MarkedIsoSource
namespace Kemeny.Catalog
open Strand CoreCode Doubling Offsets Profile
variable {r : ℕ} {c d : Code r} (φ : Iso (gr c) (gr d))
/-- Forget orientation after relabelling. -/
def edgeMap (i : Ed c) : Ed d := (φ.toDart (i,false)).1
theorem edge_image (x : Dart (Ed c)) : (φ.toDart x).1 = edgeMap φ x.1 := by sorry
/-- The induced edge bijection. -/
def edgeIso : Ed c ≃ Ed d where
  toFun := edgeMap φ
  invFun := edgeMap (invert φ)
  left_inv i := by
    exact (edge_image (invert φ) (φ.toDart (i,false))).symm.trans
      (congrArg Prod.fst (φ.toDart.symm_apply_apply (i,false)))
  right_inv i := by
    exact (edge_image φ (φ.toDart.symm (i,false))).symm.trans
      (congrArg Prod.fst (φ.toDart.apply_symm_apply (i,false)))
/-- A length-preserving core isomorphism. -/
def congruent (l : Ed c → ℤ) (t : Ed d → ℤ) :=
  ∃ ψ : Iso (gr c) (gr d), ∀ i, l i = t (edgeIso ψ i)
end Kemeny.Catalog
end MarkedIsoSource
noncomputable section MinGraphSource
namespace Kemeny.Catalog
open Strand CoreCode Profile Offsets Doubling
variable {r m : ℕ}
/-- Attainment of a numerator by a graph of given rank and size. -/
def occurs (r m : ℕ) (x : ℝ) :=
  ∃ (D V : Type) (_f : Fintype D) (_v : Fintype V) (_d : DecidableEq D) (_w : DecidableEq V)
    (G : DartGraph D V), MinTwo G ∧ G.Connected ∧ Simple G ∧ Fintype.card D = 2*m ∧
      m+1 = Fintype.card V + r ∧ ∃ i, num G m i = x
end Kemeny.Catalog
end MinGraphSource
noncomputable section LeaderSource
namespace Kemeny.Window
open CoreCode Profile Catalog Offsets Support
variable {r m : ℕ} (c : Code r)
theorem curved : Curved (rat c) := by sorry
theorem optimum : ∃ p : Ed c → ℚ, simplex p ∧ (∀ x, simplex x → form (rat c) x ≤ form (rat c) p) ∧ (∀ x, simplex x → form (rat c) x = form (rat c) p → x = p) ∧ ∃ q : Ed c → ℤ, ∀ i, (q i : ℚ) = denominator p * p i := by sorry
/-- Unique rational maximum point on the unit simplex. -/
def slope := (optimum c).choose
/-- Quadratic coefficient of the optimized numerator. -/
def leading := form (rat c) (slope c)
/-- Coordinate penalties at the simplex optimum. -/
def g := gap (rat c) (slope c)
/-- Linear cost of the lower bounds. -/
def linear := dot (g c) (liftInt (bound c))
/-- Signed displacement from the scaled optimum. -/
def offset (m : ℕ) (l : Ed c → ℤ) := fun i => (l i : ℚ) - m * slope c i
/-- The negative quadratic form on displacements of sum zero. -/
def loss (y : Ed c → ℚ) := -form (rat c) y
/-- Cost above the prescribed lower bounds. -/
def penalty (l : Ed c → ℤ) := ∑ i, g c i * ((l i : ℚ) - bound c i)
theorem simple : simplex (slope c) := by sorry
theorem nonneg (i : Ed c) : 0 ≤ g c i := by sorry
theorem zero_product (i : Ed c) : g c i * slope c i = 0 := by sorry
theorem zero_sum {l : Ed c → ℤ} (h : admissible (bound c) m l) : ∑ i, offset c m l i = 0 := by sorry
theorem expansion {l : Ed c → ℤ} (h : admissible (bound c) m l) : score c l = leading c * m^2 - linear c * m - m * penalty c l - loss c (offset c m l) := by sorry
theorem cost_nonneg {y : Ed c → ℚ} (h : ∑ i, y i = 0) : 0 ≤ loss c y := by sorry
theorem costs {l : Ed c → ℤ} (h : admissible (bound c) m l) : 0 ≤ penalty c l ∧ 0 ≤ loss c (offset c m l) ∧ ∀ i, g c i * ((l i : ℚ) - bound c i) ≤ penalty c l := by sorry
/-- Cores agreeing in both leading coefficients. -/
def Leader (p : Code r) := leading c = leading p ∧ linear c = linear p
/-- Maximize the quadratic coefficient, breaking ties by least linear cost. -/
def Top := ∀ d : Code r, leading d ≤ leading c ∧ (leading d = leading c → linear c ≤ linear d)
theorem best (hr : 2 ≤ r) : ∃ p : Code r, Top p := by sorry
end Kemeny.Window
end LeaderSource
noncomputable section SeedSource
namespace Kemeny.Window
open Profile CoreCode Offsets Support Catalog
variable {r : ℕ} (c : Code r)
/-- Sum of all prescribed minimum lengths. -/
def price := (∑ i, bound c i).toNat
/-- Multiplication by d makes each slope integral. -/
def Clears (d : ℕ) := ∀ i, ∃ z : ℤ, (z : ℚ) = d * slope c i
/-- A positive common period on all leaders. -/
def Common (p : Code r) (L : ℕ) := 0 < L ∧ ∀ d : Code r, Leader d p → Clears d L
theorem clears_own : Clears c (denominator (slope c)) := by sorry
theorem multiple {d : ℕ} (h : Clears c d) (k : ℕ) : Clears c (d*k) := by sorry
theorem period (p : Code r) : ∃ L, Common p L ∧ ∀ n, Common p n → L ≤ n := by sorry
theorem price_eq : (price c : ℤ) = ∑ i, bound c i := by sorry
theorem support_exists : ∃ i, 0 < slope c i := by sorry
/-- Componentwise floor of the scaled slope. -/
def floorPart (j : ℕ) (i : Ed c) : ℤ := ⌊(j : ℚ) * slope c i⌋
/-- Place leftover units on a positive coordinate. -/
def trial (j : ℕ) (i : Ed c) : ℤ := bound c i + floorPart c j i +
  if i = (support_exists c).choose then (j : ℤ) - ∑ k, floorPart c j k else 0
theorem floor_le (j : ℕ) : ∑ i, floorPart c j i ≤ (j : ℤ) := by sorry
theorem trial_valid (j : ℕ) : admissible (bound c) (price c + j) (trial c j) ∧ penalty c (trial c j) = 0 := by sorry
theorem translate {m n : ℕ} {l : Ed c → ℤ} (h : admissible (bound c) m l) (hz : Clears c n) : ∃ t, admissible (bound c) (m+n) t ∧ penalty c t = penalty c l ∧ offset c (m+n) t = offset c m l := by sorry
/-- Loss of the initial rounded vector. -/
def seedLoss (j : ℕ) := loss c (offset c (price c+j) (trial c j))
theorem seed (m : ℕ) (hm : price c ≤ m) : ∃ l, admissible (bound c) m l ∧ penalty c l = 0 ∧ loss c (offset c m l) = seedLoss c ((m-price c) % denominator (slope c)) := by sorry
end Kemeny.Window
end SeedSource
noncomputable section CutoffSource
namespace Kemeny.Window
open Profile CoreCode Offsets Support Catalog
variable {r : ℕ} (p : Code r)
/-- Bound on the finitely many trial losses. -/
def Budget (B : ℚ) := 0 ≤ B ∧ ∀ c : Code r, Leader c p →
  ∀ j < denominator (slope c), seedLoss c j ≤ B
theorem budget_max : ∃ B, Budget p B ∧ ∃ c : Code r, Leader c p ∧ ∃ j < denominator (slope c), seedLoss c j = B := by sorry
/-- The common first two terms for the leaders. -/
def topLine (m : ℕ) := leading p * m^2 - linear p * m
/-- Difference from the leading baseline. -/
def dropBy (c : Code r) (m : ℕ) :=
  (leading p - leading c) * m^2 + (linear c - linear p) * m
/-- Finite threshold inequalities for leaders and discarded cores. -/
def Test (T : ℚ) (J M : ℕ) :=
  0 < M ∧ 3*T < (J : ℚ)^2 ∧ ∀ c : Code r,
   (Leader c p → price c ≤ M ∧ ∀ i,
     (0 < g c i → T < M * g c i) ∧
     (0 < slope c i → (bound c i : ℚ) + J ≤ M * slope c i)) ∧
   (¬ Leader c p → T < dropBy p c M ∧
     0 < 2 * (leading p - leading c) * M + (linear c - linear p))
theorem rising (a b : ℚ) (ha : 0 ≤ a) {n m : ℕ} (hn : n ≤ m) (h : 0 < 2*a*n + b) : a * n^2 + b * n ≤ a * m^2 + b * m := by sorry
theorem grows (a b T : ℚ) (ha : 0 ≤ a) (hp : a = 0 → 0 < b) : ∃ N : ℕ, ∀ m ≥ N, T < a*m^2 + b*m ∧ 0 < 2*a*m + b := by sorry
theorem finite_cut {I : Type} [Fintype I] {f : I → ℕ → Prop} (h : ∀ i, ∃ n, ∀ m ≥ n, f i m) : ∃ n, ∀ m ≥ n, ∀ i, f i m := by sorry
theorem test_exists (hp : Top p) (T : ℚ) : ∃ J M, Test p T J M := by sorry
end Kemeny.Window
end CutoffSource
noncomputable section WindowBoxSource
namespace Kemeny.Window
open Profile CoreCode Offsets Support Catalog
variable {r m J M L : ℕ} {T : ℚ} (p c : Code r)
/-- The finite lattice window including zero-gap coordinates. -/
def Box (J a : ℕ) (y : Ed c → ℚ) :=
  Leader c p ∧ ∑ i, y i = 0 ∧ ∀ i,
    (∃ z : ℤ, (z : ℚ) = a * slope c i + y i) ∧
    -(J : ℚ) ≤ y i ∧ y i ≤ J ∧
    (slope c i = 0 → (bound c i : ℚ) ≤ y i) ∧
    (0 < g c i → y i = bound c i)
/-- Reconstruct lengths from the offset, integral in its residue class. -/
def alloc (m : ℕ) (y : Ed c → ℚ) (i : Ed c) := ⌊(m : ℚ) * slope c i + y i⌋
theorem integral {a : ℕ} {y : Ed c → ℚ} (h : Box p c J a y) (i : Ed c) : (alloc c a y i : ℚ) = a * slope c i + y i := by sorry
theorem shift (hl : Common p L) (m : ℕ) {y : Ed c → ℚ} (i : Ed c) (h : Leader c p) : (∃ z : ℤ, (z : ℚ) = (m%L : ℕ) * slope c i + y i) ↔ (∃ z : ℤ, (z : ℚ) = m * slope c i + y i) := by sorry
theorem select (hp : Top p) (ht : Test p T J M) (hl : Common p L) (hm : M ≤ m) {l : Ed c → ℤ} (h : admissible (bound c) m l) (v : topLine p m - T ≤ score c l) : Box p c J (m%L) (offset c m l) ∧ penalty c l = 0 := by sorry
theorem fill (ht : Test p T J M) (hl : Common p L) (hm : M ≤ m) {y : Ed c → ℚ} (h : Box p c J (m%L) y) : admissible (bound c) m (alloc c m y) ∧ offset c m (alloc c m y) = y ∧ score c (alloc c m y) = topLine p m - loss c y := by sorry
end Kemeny.Window
end WindowBoxSource
noncomputable section WindowListSource
namespace Kemeny.Window
open CoreCode Profile Offsets Catalog
variable {r m a M L J : ℕ} {T B A : ℚ} (p : Code r)
/-- A labelled core and a rational displacement. -/
abbrev Cell (r : ℕ) := Σ c : Code r, Ed c → ℚ
/-- The constant loss attached to an offset. -/
def cost (s : Cell r) := loss s.1 s.2
/-- Conditions for an entry in the box. -/
def valid (J a : ℕ) (s : Cell r) := Box p s.1 J a s.2
/-- Length vector for a given family and edge count. -/
def candidates (m : ℕ) (s : Cell r) := alloc s.1 m s.2
theorem alloc_offset (c : Code r) (m : ℕ) (l : Ed c → ℤ) : alloc c m (offset c m l) = l := by sorry
theorem large (hL : 0 < L) (ha : a < L) (M : ℕ) : ∃ n ≥ M, n % L = a := by sorry
theorem finite_box (ht : Test p T J M) (hl : Common p L) (ha : a < L) : ∃ S : Finset (Cell r), ∀ s, s ∈ S ↔ valid p J a s := by sorry
theorem floor_score (hb : Budget p B) (ht : Test p T J M) (hm : M ≤ m) : ∃ l, admissible (bound p) m l ∧ topLine p m - B ≤ score p l := by sorry
theorem box_min (hp : Top p) (hb : Budget p B) (ha : 0 ≤ A) (ht : Test p (B+A) J M) (hl : Common p L) (haL : a < L) : ∃ δ : ℚ, 0 ≤ δ ∧ δ ≤ B ∧ (∃ s, valid p J a s ∧ cost s = δ) ∧ ∀ s, valid p J a s → δ ≤ cost s := by sorry
/-- Offsets whose losses are within A of the best. -/
def Listed (J a : ℕ) (δ A : ℚ) (s : Cell r) := valid p J a s ∧ cost s ≤ δ+A
theorem exact_list (hr : 2 ≤ r) (hp : Top p) (hb : Budget p B) (ha : 0 ≤ A) (ht : Test p (B+A) J M) (hl : Common p L) (haL : a < L) : ∃ (δ : ℚ) (S : Finset (Cell r)), 0 ≤ δ ∧ δ ≤ B ∧ (∀ s, s ∈ S ↔ Listed p J a δ A s) ∧ ∀ m ≥ M, m%L = a → IsGreatest {x | occurs r m x} ((topLine p m - δ : ℚ) : ℝ) ∧ (∀ s ∈ S, admissible (bound s.1) m (candidates m s) ∧ score s.1 (candidates m s) = topLine p m - cost s ∧ 0 ≤ cost s - δ ∧ cost s - δ ≤ A) ∧ ∀ c : Code r, ∀ l, admissible (bound c) m l → (topLine p m - δ - score c l ≤ A ↔ ∃ y, (⟨c,y⟩ : Cell r) ∈ S ∧ alloc c m y = l) := by sorry
end Kemeny.Window
end WindowListSource
noncomputable section WindowIsoSource
namespace Kemeny.Window
open Strand CoreCode Catalog Offsets FirstHit Doubling
variable {r : ℕ} {c d : Code r} (φ : Iso (gr c) (gr d))
theorem fund_iso (i j : Dart (Ed c)) : fund d (φ.toDart i) (φ.toDart j) = fund c i j := by sorry
theorem real_iso (x : Ed d → ℝ) : form (mat c) (x ∘ (edgeIso φ)) = form (mat d) x := by sorry
theorem form_iso (x : Ed d → ℚ) : form (rat c) (x ∘ (edgeIso φ)) = form (rat d) x := by sorry
theorem fixes (i : Ed c) : slope d (edgeIso φ i) = slope c i := by sorry
/-- Equivalence by an isomorphism transporting offsets. -/
def orbit (a b : Cell r) :=
  ∃ ψ : Iso (gr a.1) (gr b.1), ∀ i, a.2 i = b.2 (edgeIso ψ i)
theorem orbit_equiv : Equivalence (@orbit r) := by sorry
theorem offset_orbit {p : Code r} {J a m : ℕ} (s t : Cell r) (hs : valid p J a s) (ht : valid p J a t) {T : ℚ} {M L : ℕ} (h : Test p T J M) (hl : Common p L) (hm : M ≤ m) (he : m%L = a) : congruent (c:=s.1) (d:=t.1) (candidates m s) (candidates m t) ↔ orbit s t := by sorry
theorem representatives {X : Type} (R : X → X → Prop) (h : Equivalence R) (S : Finset X) : ∃ U : Finset X, U ⊆ S ∧ (∀ x ∈ S, ∃ y ∈ U, R x y) ∧ ∀ x ∈ U, ∀ y ∈ U, R x y → x = y := by sorry
end Kemeny.Window
end WindowIsoSource
noncomputable section MaxGraphSource
namespace Kemeny.Window
open Catalog Profile CoreCode Strand Offsets
variable {r m M L J a : ℕ} {p c d : Code r} {A B : ℚ}
theorem same_value {l : Ed c → ℤ} {t : Ed d → ℤ} (h : congruent (c:=c) (d:=d) l t) : score c l = score d t := by sorry
/-- Exact optimization and near-optimization list in one residue class. -/
def Spec (p : Code r) (M L a : ℕ) (A δ : ℚ) (U : Finset (Cell r)) :=
  0 ≤ δ ∧ ∀ m ≥ M, m%L = a →
    IsGreatest {x | occurs r m x} ((topLine p m - δ : ℚ) : ℝ) ∧
    (∀ s ∈ U, admissible (bound s.1) m (candidates m s) ∧
      (∀ i, (candidates m s i : ℚ) = m * slope s.1 i + s.2 i) ∧
      topLine p m - δ - score s.1 (candidates m s) = cost s - δ ∧
      0 ≤ cost s - δ ∧ cost s - δ ≤ A) ∧
    (∀ s ∈ U, ∀ t ∈ U, congruent (c:=s.1) (d:=t.1) (candidates m s) (candidates m t) → s = t) ∧
    ∀ c : Code r, ∀ l, admissible (bound c) m l →
      (topLine p m - δ - score c l ≤ A ↔
        ∃ t ∈ U, congruent (c:=c) (d:=t.1) l (candidates m t))
theorem quotient (hr : 2 ≤ r) (hp : Top p) (hb : Budget p B) (ha : 0 ≤ A) (ht : Test p (B+A) J M) (hl : Common p L) (haL : a < L) : ∃ (δ : ℚ) (U : Finset (Cell r)), Spec p M L a A δ U := by sorry
theorem maximum (hr : 2 ≤ r) (ha : 0 ≤ A) : ∃ (p : Code r) (B : ℚ) (M L J : ℕ) (δ : Fin L → ℚ) (U : Fin L → Finset (Cell r)), Top p ∧ Budget p B ∧ Test p (B+A) J M ∧ Common p L ∧ (∀ n, Common p n → L ≤ n) ∧ ∀ a, Spec p M L a.val A (δ a) (U a) := by sorry
/-- Number of representatives in the current residue. -/
def representativeCount {L : ℕ} (h : 0 < L) (U : Fin L → Finset (Cell r)) (m : ℕ) :=
  (U ⟨m%L,Nat.mod_lt _ h⟩).card
theorem periodic (h : 0 < L) (U : Fin L → Finset (Cell r)) (n : ℕ) : representativeCount h U (n+L) = representativeCount h U n := by sorry
theorem time_bound {l : Ed c → ℤ} (hm : 0 < m) (hl : Leader c p) (h : admissible (bound c) m l) (i : Ed c) (hi : bound c i < l i) {q : ℚ} (hq : topLine p m - B ≤ q) : g c i / 2 - B / (2*m) ≤ (q / (2*m) - 1/2) - (score c l / (2*m) - 1/2) := by sorry
/-- A core with integer edge labels. -/
abbrev Vector (r : ℕ) := Σ d : Code r, Ed d → ℤ
/-- Isomorphism preserving the integer length vectors. -/
def equivLen (x y : Vector r) :=
  congruent (c:=x.1) (d:=y.1) x.2 y.2
theorem lenEquivalence : Equivalence (@equivLen r) := by sorry
theorem small_table (r m : ℕ) : ∃ U : Finset (Vector r), (∀ x ∈ U, admissible (bound x.1) m x.2) ∧ (∀ x : Vector r, admissible (bound x.1) m x.2 → ∃ y ∈ U, equivLen x y) ∧ ∀ x ∈ U, ∀ y ∈ U, equivLen x y → x = y := by sorry
end Kemeny.Window
end MaxGraphSource
