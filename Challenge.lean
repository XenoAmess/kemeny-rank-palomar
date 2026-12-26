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
public import Mathlib.Data.Fintype.Prod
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
theorem norm_loss (hd : G.MinThree) (u : D → ℝ) : (∑ i, u i ^ 2) - (∑ i, G.transition u i ^ 2) = ∑ i, G.weight i * G.jump u i ^ 2 := by sorry
variable {u z : D → ℝ}
theorem energy_decomposition (hd : G.MinThree) (hz : ∀ i, z i = u i - G.transition u i) (hs : ∀ i, z (G.rev i) = z i) : (∑ i, z i * u i) - (1 / 2) * (∑ i, z i ^ 2) = (1 / 6) * (∑ i, z i ^ 2) + (1 / 2) * (∑ i, (G.weight i - 1 / 3) * G.jump u i ^ 2) + (1 / 24) * (∑ i, (G.jump u i - G.jump u (G.rev i)) ^ 2) := by sorry
theorem energy_lower_bound (hd : G.MinThree) (hz : ∀ i, z i = u i - G.transition u i) (hs : ∀ i, z (G.rev i) = z i) : (1 / 6) * (∑ i, z i ^ 2) ≤ (∑ i, z i * u i) - (1 / 2) * (∑ i, z i ^ 2) := by sorry
theorem energy_pos (hd : G.MinThree) (hz : ∀ i, z i = u i - G.transition u i) (hs : ∀ i, z (G.rev i) = z i) (hne : z ≠ 0) : 0 < (∑ i, z i * u i) - (1 / 2) * (∑ i, z i ^ 2) := by sorry
theorem energy_eq_iff (hd : G.MinThree) (hz : ∀ i, z i = u i - G.transition u i) (hs : ∀ i, z (G.rev i) = z i) : (∑ i, z i * u i) - (1 / 2) * (∑ i, z i ^ 2) = (1 / 6) * (∑ i, z i ^ 2) ↔ (∀ v, ∑ i ∈ G.outgoing v, z i = 0) ∧ (∀ i, z i ≠ 0 → G.degree (G.tail i) = 3) := by sorry
theorem energy_sharp : ∃ (G : DartGraph (Fin 6) Bool) (u z : Fin 6 → ℝ), G.MinThree ∧ (∀ i, z i = u i - G.transition u i) ∧ (∀ i, z (G.rev i) = z i) ∧ z ≠ 0 ∧ (∑ i, z i * u i) - (1 / 2) * (∑ i, z i ^ 2) = (1 / 6) * (∑ i, z i ^ 2) := by sorry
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
theorem Solves.unique (hh : C.Solves t h) {g : S → ℝ} (hg : C.Solves t g) : h = g := by sorry
theorem Solves.total_mass (hh : C.Solves t h) (s : S) : IsLUB (Set.range fun n : ℕ => ∑ k ∈ Finset.range (n + 1), C.first t k s) 1 := by sorry
theorem Solves.expectation (hh : C.Solves t h) (s : S) : IsLUB (Set.range fun n : ℕ => ∑ k ∈ Finset.range (n + 1), (k : ℝ) * C.first t k s) (h s) := by sorry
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
theorem total_eq_card : E.total = Fintype.card E.State := by sorry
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
theorem stationary (f : E.State → ℝ) : ∑ s, E.chain.step f s = ∑ s, f s := by sorry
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
theorem transition_nonneg (s r : E.State) : 0 ≤ E.transition s r := by sorry
theorem transition_row (s : E.State) : ∑ r, E.transition s r = 1 := by sorry
theorem transition_col (r : E.State) : ∑ s, E.transition s r = 1 := by sorry
/-- The vector of lengths centered by a sink at one dart. -/
def charge (j i : D) : ℝ := (E.x i : ℝ) - if i = j then E.total else 0
/-- The difference in Poisson potentials between two segment starts. -/
def headHit (j i : D) : ℝ := act F (E.charge j) i - act F (E.charge j) j
variable {E F}
theorem Poisson.head_step (h : E.Poisson F) {j i : D} (hne : i ≠ j) : E.headHit F j i = (E.x i : ℝ) + act E.P (E.headHit F j) i := by sorry
variable (E F)
/-- The start-to-start potential corrected for both positions and a missed target. -/
def value (t s : E.State) : ℝ :=
  E.headHit F t.1 s.1 + t.2.val - s.2.val +
    if s.1 = t.1 ∧ t.2.val < s.2.val then E.total else 0
variable {E F}
theorem Poisson.solves (h : E.Poisson F) (t : E.State) : E.chain.Solves t (E.value F t) := by sorry
theorem Poisson.hit_start (h : E.Poisson F) (i j : D) (a : Fin (E.x j)) : E.chain.meanHit ⟨j, a⟩ (E.start i) = E.headHit F j i + a.val := by sorry
theorem Poisson.first_law (h : E.Poisson F) (t s : E.State) : (∀ n, 0 ≤ E.chain.first t n s) ∧ IsLUB (Set.range fun n : ℕ => ∑ k ∈ Finset.range (n + 1), E.chain.first t k s) 1 ∧ IsLUB (Set.range fun n : ℕ => ∑ k ∈ Finset.range (n + 1), (k : ℝ) * E.chain.first t k s) (E.chain.meanHit t s) := by sorry
theorem Poisson.matrix_iff (h : E.Poisson F) (t : E.State) (g : E.State → ℝ) : (g t = 0 ∧ ∀ s, s ≠ t → g s = 1 + ∑ r, E.transition s r * g r) ↔ g = E.chain.meanHit t := by sorry
theorem Poisson.irreducible (h : E.Poisson F) (s t : E.State) : Relation.ReflTransGen (fun i j => 0 < E.transition i j) s t := by sorry
theorem Poisson.head_unique (h : E.Poisson F) {j : D} {g : D → ℝ} (hg : g j = 0) (hstep : ∀ i, i ≠ j → g i = (E.x i : ℝ) + act E.P g i) : g = E.headHit F j := by sorry
variable (E F)
/-- Mean time to a uniformly chosen target from the given start. -/
def kemeny (s : E.State) : ℝ := (∑ t, E.chain.meanHit t s) / E.total
/-- The directed-length quadratic with the half-square correction. -/
def quadratic (F : D → D → ℝ) : ℝ :=
  E.total * (∑ j, F j j * E.x j) - (∑ i, ∑ j, (E.x i : ℝ) * F i j * E.x j) +
    (1 / 2) * ∑ j, (E.x j : ℝ) ^ 2
variable {E F}
theorem Poisson.kemeny_formula (h : E.Poisson F) (s : E.State) : E.total * (E.kemeny s + 1 / 2) = E.quadratic F := by sorry
theorem Poisson.independent (h : E.Poisson F) (s r : E.State) : E.kemeny s = E.kemeny r := by sorry
theorem Fundamental.kemeny_formula (h : E.Fundamental F) (s : E.State) : E.total * (E.kemeny s + 1 / 2) = E.total * (∑ j, F j j * E.x j) - (∑ i, ∑ j, (E.x i : ℝ) * F i j * E.x j) + (1 / 2) * ∑ j, (E.x j : ℝ) ^ 2 := by sorry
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
theorem kernel_act (u : D → ℝ) (i : D) : act G.kernel u i = G.transition u i := by sorry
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
theorem harmonic_constant (hd : G.MinThree) (hconn : G.Connected) (u : D → ℝ) (hh : ∀ i, G.transition u i = u i) (i j : D) : u i = u j := by sorry
theorem fundamental_exists (hd : G.MinThree) (hconn : G.Connected) (x : D → ℕ) (hx : ∀ i, 0 < x i) : ∃ F, (G.expansion hd x hx).Fundamental F := by sorry
/-- A chosen fundamental inverse, independent of length. -/
def fundamental (hd : G.MinThree) (hconn : G.Connected) : D → D → ℝ :=
  Classical.choose (G.fundamental_exists hd hconn (fun _ => 1) (fun _ => Nat.one_pos))
theorem isFundamental (hd : G.MinThree) (hconn : G.Connected) (x : D → ℕ) (hx : ∀ i, 0 < x i) : (G.expansion hd x hx).Fundamental (G.fundamental hd hconn) := by sorry
theorem fundamental_unique (hd : G.MinThree) (hconn : G.Connected) {x : D → ℕ} {hx : ∀ i, 0 < x i} {F : D → D → ℝ} (hf : (G.expansion hd x hx).Fundamental F) : F = G.fundamental hd hconn := by sorry
theorem poisson (hd : G.MinThree) (hconn : G.Connected) {z : D → ℝ} (h0 : ∑ i, z i = 0) (i : D) : z i = act (G.fundamental hd hconn) z i - G.transition (act (G.fundamental hd hconn) z) i := by sorry
theorem kemeny_formula (hd : G.MinThree) (hconn : G.Connected)
    (x : D → ℕ) (hx : ∀ i, 0 < x i) (s : (G.expansion hd x hx).State) :
    let E := G.expansion hd x hx
    E.total * (E.kemeny s + 1 / 2) = E.quadratic (G.fundamental hd hconn) := by sorry
end DartGraph
end Kemeny
end KernelSource

noncomputable section OffsetsSource
namespace Kemeny.Offsets
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
theorem eventual_minimizers {X : Type*} (F : ℕ → X → Prop) (c f : X → R) (m : ℕ → ℕ) (hm : ∀ k, k ≤ m k) (hmono : ∀ {j k x}, j ≤ k → F j x → F k x) (hc : ∀ {k x}, F k x → 0 ≤ c x) (hbase : ∃ x, (∃ k, F k x) ∧ c x = 0) (hfinite : ∀ B, ∃ s : Finset X, ∀ x, (∃ k, F k x) → f x ≤ B → x ∈ s) : ∃ (S : Finset X) (v : R) (N : ℕ), S.Nonempty ∧ ∀ k ≥ N, (∀ x ∈ S, F k x ∧ c x = 0 ∧ f x = v) ∧ ∀ x, F k x → (m k : R) * c x + f x ≤ v → x ∈ S := by sorry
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
theorem eventual_affine : ∃ (S : Finset (ι → ℤ)) (v : R) (N : ℕ), S.Nonempty ∧ ∀ k ≥ N, (∀ l, A.feasible k l → v ≤ A.loss k l) ∧ (∀ l, A.optimal k l ↔ ∃ x ∈ S, l = A.translate k x) ∧ ∀ l, A.optimal k l → A.penalty l = 0 ∧ A.loss k l = v ∧ ∀ i, 0 < A.g i → l i = A.b i := by sorry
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
theorem gap_nonneg (hsymm : ∀ i j, H i j = H j i) (hp : simplex p) (hmax : ∀ x, simplex x → form H x ≤ form H p) (i : ι) : 0 ≤ gap H p i := by sorry
omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem form_centered (hsymm : ∀ i j, H i j = H j i) (p x : ι → K) (m : K) (hx : ∑ i, x i = m) : form H x = m ^ 2 * form H p - m * dot (gap H p) x + form H (fun i => x i - m * p i) := by sorry
/-- The quadratic leading term minus the linear lower-bound cost. -/
def baseline (H : ι → ι → K) (p : ι → K) (b : ι → ℤ) (m : ℕ) : K :=
  (m : K) ^ 2 * form H p - m * dot (gap H p) (liftInt b)
/-- The integral simplex with coordinate lower bounds. -/
def admissible (b : ι → ℤ) (m : ℕ) (l : ι → ℤ) : Prop :=
  ∑ i, l i = (m : ℤ) ∧ ∀ i, b i ≤ l i
/-- A feasible integer vector with greatest objective. -/
def maximizes (H : ι → ι → K) (b : ι → ℤ) (m : ℕ) (l : ι → ℤ) : Prop :=
  admissible b m l ∧ ∀ l', admissible b m l' → form H (liftInt l') ≤ form H (liftInt l)
theorem eventual_quadratic [Archimedean K] (H : ι → ι → K) (b : ι → ℤ) (r L : ℕ)
    (p : ι → K) (q : ι → ℤ)
    (hsymm : ∀ i j, H i j = H j i)
    (hcurv : ∀ y, ∑ i, y i = 0 → ∑ i, y i ^ 2 ≤ 3 * (-form H y))
    (hp : simplex p) (hmax : ∀ x, simplex x → form H x ≤ form H p)
    (hL : 0 < L) (hq : ∀ i, (q i : K) = L * p i) :
    ∃ (S : Finset (ι → ℤ)) (v : K) (N : ℕ), S.Nonempty ∧ ∀ k ≥ N,
      let m := r + k * L
      (∀ l, admissible b m l → form H (liftInt l) ≤ baseline H p b m - v) ∧
      (∀ l, maximizes H b m l ↔ ∃ x ∈ S, l = fun i => x i + k * q i) ∧
      ∀ l, maximizes H b m l → form H (liftInt l) = baseline H p b m - v ∧
        ∀ i, 0 < gap H p i → l i = b i := by sorry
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
theorem project (hs : ∀ i j, H i j = H j i) (hc : Curved H) (s : Finset ι) (x : ι → K) : ∃ p, (∑ i, p i) = ∑ i, x i ∧ (∀ i, i ∉ s → p i = x i) ∧ ∀ d, Tangent s d → cross H d p = 0 := by sorry
theorem exists_maximum [Nonempty ι] (hs : ∀ i j, H i j = H j i) (hc : Curved H) : ∃ p, simplex p ∧ ∀ x, simplex x → form H x ≤ form H p := by sorry
theorem certificate (hs : ∀ i j, H i j = H j i) (hc : Curved H) {p : ι → K} (hp : simplex p) (hg : ∀ i, 0 ≤ gap H p i) (x : ι → K) (hx : simplex x) : (∑ i, (x i - p i) ^ 2) ≤ 3 * (form H p - form H x) := by sorry
theorem unique_maximum (hs : ∀ i j, H i j = H j i) (hc : Curved H) {p : ι → K} (hp : simplex p) (hg : ∀ i, 0 ≤ gap H p i) (x : ι → K) (hx : simplex x) : form H x ≤ form H p ∧ (form H x = form H p → x = p) := by sorry
/-- The product of the denominators of all rational coordinates. -/
def denominator (p : ι → ℚ) : ℕ := ∏ i, (p i).den
theorem clear_denominators (p : ι → ℚ) : ∃ q : ι → ℤ, ∀ i, (q i : ℚ) = denominator p * p i := by sorry
/-- Scalar extension of a rational matrix. -/
def extend (A : ι → ι → ℚ) (i j : ι) : K := A i j
/-- Coordinatewise scalar extension of a rational vector. -/
def liftRat (p : ι → ℚ) (i : ι) : K := p i
theorem rational_maximum [Nonempty ι] (A : ι → ι → ℚ) (hA : ∀ i j, H i j = A i j) (hs : ∀ i j, H i j = H j i) (hc : Curved H) : ∃ (p : ι → ℚ) (q : ι → ℤ), simplex (liftRat (K := K) p) ∧ (∀ x, simplex x → form H x ≤ form H (liftRat p)) ∧ (∀ x, simplex x → form H x = form H (liftRat p) → x = liftRat p) ∧ 0 < denominator p ∧ ∀ i, (q i : K) = denominator p * liftRat p i := by sorry
theorem rational_progressions [Nonempty ι] [Archimedean K]
    (A : ι → ι → ℚ) (hA : ∀ i j, H i j = A i j)
    (hs : ∀ i j, H i j = H j i) (hc : Curved H) :
    ∃ (p : ι → ℚ) (q : ι → ℤ), simplex (liftRat (K := K) p) ∧
      (∀ x, simplex x → form H x ≤ form H (liftRat p)) ∧
      0 < denominator p ∧ (∀ i, (q i : K) = denominator p * liftRat p i) ∧
      ∀ (b : ι → ℤ) (r : ℕ), ∃ (S : Finset (ι → ℤ)) (v : ℚ) (N : ℕ),
        S.Nonempty ∧ ∀ k ≥ N,
          let m := r + k * denominator p
          (∀ l, admissible b m l → form H (liftInt l) ≤ baseline H (liftRat p) b m - v) ∧
          (∀ l, maximizes H b m l ↔ ∃ x ∈ S, l = fun i => x i + k * q i) ∧
          ∀ l, maximizes H b m l → form H (liftInt l) = baseline H (liftRat p) b m - v ∧
            ∀ i, 0 < gap H (liftRat p) i → l i = b i := by sorry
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
omit [Fintype ι] in
theorem symmetric (i j : ι) : H F i j = H F j i := by sorry
theorem form_duplicate (x : ι → ℝ) : form (H F) x = (∑ d, duplicate x d) * (∑ d, F d d * duplicate x d) - (∑ d, duplicate x d * act F (duplicate x) d) + (1 / 2) * ∑ d, duplicate x d ^ 2 := by sorry
variable {F} {E : Expansion (Dart ι)}
theorem kemeny_form (hP : E.Poisson F) {x : ι → ℝ} (hx : ∀ d, (E.x d : ℝ) = duplicate x d) (s : E.State) : (2 * ∑ i, x i) * (E.kemeny s + 1 / 2) = form (H F) x := by sorry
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
theorem curvature_eq_iff (y : ι → ℝ) (hy : ∑ i, y i = 0) : ∑ i, y i ^ 2 = 3 * (-form (H F) y) ↔ (∀ v, ∑ d ∈ G.outgoing v, duplicate y d = 0) ∧ (∀ d, duplicate y d ≠ 0 → G.degree (G.tail d) = 3) := by sorry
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
theorem stretch_value (hP : E.Poisson F) (hl : admissible b m l) (s : (stretch E hb hl).State) : 2 * (m : ℝ) * ((stretch E hb hl).kemeny s + 1 / 2) = form (H F) (liftInt l) := by sorry
/-- Maximal target average among all admissible lengths and starting states. -/
def maximizesKemeny (E : Expansion (Dart ι)) (hb : ∀ i, 0 < b i) (m : ℕ) (l : ι → ℤ) : Prop :=
  ∃ hl : admissible b m l, ∀ (s : (stretch E hb hl).State)
    (l' : ι → ℤ) (hl' : admissible b m l') (s' : (stretch E hb hl').State),
    (stretch E hb hl').kemeny s' ≤ (stretch E hb hl).kemeny s
theorem maximizesKemeny_iff [Nonempty ι] (hP : E.Poisson F) : maximizesKemeny E hb m l ↔ maximizes (H F) b m l := by sorry
theorem eventual_kemeny [Nonempty ι] (hc : Compatible G E) (hP : E.Poisson F)
    (r L : ℕ) (p : ι → ℝ) (q : ι → ℤ)
    (hp : simplex p) (hmax : ∀ x, simplex x → form (H F) x ≤ form (H F) p)
    (hL : 0 < L) (hq : ∀ i, (q i : ℝ) = L * p i) :
    ∃ (S : Finset (ι → ℤ)) (v : ℝ) (N : ℕ), S.Nonempty ∧ ∀ k ≥ N,
      let m := r + k * L
      (∀ l, maximizesKemeny E hb m l ↔ ∃ x ∈ S, l = fun i => x i + k * q i) ∧
      (∀ l (hl : admissible b m l) (s : (stretch E hb hl).State),
        2 * (m : ℝ) * ((stretch E hb hl).kemeny s + 1 / 2) ≤ baseline (H F) p b m - v) ∧
      ∀ l (hl : admissible b m l), maximizesKemeny E hb m l →
        (∀ s : (stretch E hb hl).State,
          2 * (m : ℝ) * ((stretch E hb hl).kemeny s + 1 / 2) = baseline (H F) p b m - v) ∧
        ∀ i, 0 < gap (H F) p i → l i = b i := by sorry
end Optimization
end Kemeny.Doubling
end DoublingSource

noncomputable section RationalSource
namespace Kemeny
open FirstHit
section Descent
variable {I J : Type*}
theorem rational_solution (S : Finset J) (A : I → J → ℚ) (b : I → ℚ) (u : J → ℝ) (hu : ∀ i, ∑ j ∈ S, (A i j : ℝ) * u j = (b i : ℝ)) : ∃ v : J → ℚ, ∀ i, ∑ j ∈ S, A i j * v j = b i := by sorry
theorem rational_unique [Fintype J] (A : I → J → ℚ) (b : I → ℚ) (u : J → ℝ) (hu : ∀ i, ∑ j, (A i j : ℝ) * u j = (b i : ℝ)) (huniq : ∀ w : J → ℝ, (∀ i, ∑ j, (A i j : ℝ) * w j = (b i : ℝ)) → u = w) : ∃ v : J → ℚ, ∀ j, u j = (v j : ℝ) := by sorry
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
theorem fundamental_rational (hd : G.MinThree) (hconn : G.Connected) : ∃ B : D → D → ℚ, ∀ i j, G.fundamental hd hconn i j = (B i j : ℝ) := by sorry
end DartGraph
namespace Doubling
variable {ι : Type*} [DecidableEq ι]
/-- The unsymmetrized rational length coefficient. -/
def rawQ (B : Dart ι → Dart ι → ℚ) (i j : ι) : ℚ :=
  2 * (∑ a : Bool, B (i, a) (i, a)) - (∑ a : Bool, ∑ c : Bool, B (i, a) (j, c)) +
    if i = j then 1 else 0
/-- The symmetric rational length coefficient. -/
def HQ (B : Dart ι → Dart ι → ℚ) (i j : ι) : ℚ := (rawQ B i j + rawQ B j i) / 2
theorem HQ_cast (B : Dart ι → Dart ι → ℚ) (i j : ι) : (HQ B i j : ℝ) = H (fun d e => (B d e : ℝ)) i j := by sorry
variable [Fintype ι] {V : Type*} [DecidableEq V]
theorem H_rational (G : DartGraph (ι × Bool) V) (hd : G.MinThree) (hconn : G.Connected) : ∃ A : ι → ι → ℚ, ∀ i j, H (G.fundamental hd hconn) i j = (A i j : ℝ) := by sorry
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
theorem strict_midpoint (hsymm : ∀ i j, H i j = H j i) (hcurv : ∀ u, ∑ i, u i = 0 → ∑ i, u i ^ 2 ≤ 3 * (-form H u)) (hx : admissible b m x) (hy : admissible b m y) (hmid : ∀ i, x i + y i = 2 * z i) (hne : x ≠ y) : form H (liftInt x) + form H (liftInt y) < 2 * form H (liftInt z) := by sorry
theorem minimizes_single_excess (hsymm : ∀ i j, H i j = H j i) (hcurv : ∀ u, ∑ i, u i = 0 → ∑ i, u i ^ 2 ≤ 3 * (-form H u)) (hx : minimizes H b m x) {i j : ι} (hi : b i < x i) (hj : b j < x j) : i = j := by sorry
theorem maximizes_parity_unique (hsymm : ∀ i j, H i j = H j i) (hcurv : ∀ u, ∑ i, u i = 0 → ∑ i, u i ^ 2 ≤ 3 * (-form H u)) (hx : maximizes H b m x) (hy : maximizes H b m y) (hpar : ∀ i, x i % 2 = y i % 2) : x = y := by sorry
theorem minimizes_vertex [Nonempty ι] (hsymm : ∀ i j, H i j = H j i) (hcurv : ∀ u, ∑ i, u i = 0 → ∑ i, u i ^ 2 ≤ 3 * (-form H u)) (hx : minimizes H b m x) : ∃ i, x i = b i + ((m : ℤ) - ∑ j, b j) ∧ ∀ j, j ≠ i → x j = b j := by sorry
theorem maximizers_card_le [Nonempty ι] (hsymm : ∀ i j, H i j = H j i) (hcurv : ∀ u, ∑ i, u i = 0 → ∑ i, u i ^ 2 ≤ 3 * (-form H u)) (s : Finset (ι → ℤ)) (hs : ∀ l ∈ s, maximizes H b m l) : s.card ≤ 2 ^ (Fintype.card ι - 1) := by sorry
end Kemeny.Offsets
end MinimumSource

noncomputable section CoreOptSource
namespace Kemeny
open Doubling Offsets Support
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [DecidableEq V]
variable (G : DartGraph (Dart ι) V) (hd : G.MinThree) (hc : G.Connected)
/-- The expansion with unit length on every dart. -/
def unitExpansion := G.expansion hd (fun _ => 1) (fun _ => Nat.one_pos)
theorem fixed_core (hr : ∀ d, (G.rev d).1 = d.1) :
    let E := unitExpansion G hd
    let M := H (G.fundamental hd hc)
    ∃ (p : ι → ℚ) (q : ι → ℤ), simplex (liftRat (K := ℝ) p) ∧
      (∀ x, simplex x → form M x ≤ form M (liftRat p)) ∧
      0 < denominator p ∧ (∀ i, (q i : ℝ) = denominator p * liftRat p i) ∧
      ∀ (b : ι → ℤ) (hb : ∀ i, 0 < b i) (r : ℕ),
      ∃ (S : Finset (ι → ℤ)) (v : ℚ) (N : ℕ), S.Nonempty ∧ ∀ k ≥ N,
        let m := r + k * denominator p
        (∀ l, maximizesKemeny E hb m l ↔ ∃ x ∈ S, l = fun i => x i + k * q i) ∧
        (∀ l (hl : admissible b m l) (s : (stretch E hb hl).State),
          2 * (m : ℝ) * ((stretch E hb hl).kemeny s + 1 / 2) ≤ baseline M (liftRat p) b m - v) ∧
        ∀ l (hl : admissible b m l), maximizesKemeny E hb m l →
          (∀ s : (stretch E hb hl).State,
            2 * (m : ℝ) * ((stretch E hb hl).kemeny s + 1 / 2) = baseline M (liftRat p) b m - v) ∧
          ∀ i, 0 < gap M (liftRat p) i → l i = b i := by sorry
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
theorem bridge_iff_no_bypass (hr : ∀ d, (G.rev d).1 = d.1) (e : ι) : Bridge G e ↔ ¬ Bypass G e := by sorry
variable [Fintype ι] [DecidableEq ι] [DecidableEq V]
/-- Opposite unit loads on the two orientations of one edge. -/
def edgeCharge (e : ι) (d : Dart ι) : ℝ :=
  (if d = (e, false) then 1 else 0) - (if d = (e, true) then 1 else 0)
variable (hd : G.MinThree) (hc : G.Connected)
/-- The fundamental matrix applied to the signed edge load. -/
def potential (e : ι) : Dart ι → ℝ := act (G.fundamental hd hc) (edgeCharge e)
theorem diag_loss (e : ι) : 2 * (H (G.fundamental hd hc) e e - 2) = ∑ d, G.weight d * G.jump (potential G hd hc e) d ^ 2 := by sorry
theorem diag_ge_two (e : ι) : 2 ≤ H (G.fundamental hd hc) e e := by sorry
include hd hc in
theorem unpaired_null (f : V → ℝ)
    (hne : ∃ i j, f (G.tail i) ≠ f (G.tail j)) :
    let u := fun d => f (G.tail d)
    let z := fun d => u d - G.transition u d
    z ≠ 0 ∧ (∑ d, z d) = 0 ∧
      (∑ d, z d * act (G.fundamental hd hc) z d) - (1 / 2) * (∑ d, z d ^ 2) = 0 := by sorry
variable (hr : ∀ d, (G.rev d).1 = d.1)
include hr
theorem diag_eq_two_iff (e : ι) : H (G.fundamental hd hc) e e = 2 ↔ Bridge G e := by sorry
theorem diag_eq_two_iff_no_bypass (e : ι) : H (G.fundamental hd hc) e e = 2 ↔ ¬ Bypass G e := by sorry
theorem diag_gt_two_iff (e : ι) : 2 < H (G.fundamental hd hc) e e ↔ Bypass G e := by sorry
theorem diag_gt_two_loop (e : ι) (hloop : G.tail (e, false) = G.tail (e, true)) : 2 < H (G.fundamental hd hc) e e := by sorry
theorem diag_gt_two_parallel (e : ι) (d : Dart ι) (hne : d.1 ≠ e) (ha : G.tail d = G.tail (e, false)) (hb : G.tail (G.rev d) = G.tail (e, true)) : 2 < H (G.fundamental hd hc) e e := by sorry
end Kemeny.Doubling
end BridgeSource

noncomputable section DiagonalSource
namespace Kemeny.Doubling
variable {ι V : Type*} (G : DartGraph (Dart ι) V)
variable [Fintype ι] [DecidableEq ι] [DecidableEq V]
variable (hd : G.MinThree) (hc : G.Connected) (hr : ∀ d, (G.rev d).1 = d.1)
/-- The mean of the two endpoint weights. -/
def resistance (d : Dart ι) : ℝ := (G.weight d + G.weight (G.rev d)) / 2
omit [DecidableEq ι] in
theorem resistance_rev (d : Dart ι) : resistance G (G.rev d) = resistance G d := by sorry
include hd in
omit [DecidableEq ι] in
theorem resistance_pos (d : Dart ι) : 0 < resistance G d := by sorry
include hr
omit [Fintype ι] [DecidableEq ι] [DecidableEq V] in
theorem rev_endpoint (e : ι) : G.rev (e, false) = (e, true) := by sorry
omit [Fintype ι] [DecidableEq V] in
theorem charge_rev (e : ι) (d : Dart ι) : edgeCharge e (G.rev d) = -edgeCharge e d := by sorry
theorem jump_antisymmetric (e : ι) (d : Dart ι) : G.jump (potential G hd hc e) (G.rev d) = -G.jump (potential G hd hc e) d := by sorry
theorem charge_drop (e : ι) (d : Dart ι) :
    let u := potential G hd hc e
    edgeCharge e d = G.mean u (G.tail d) - G.mean u (G.tail (G.rev d)) +
      resistance G d * G.jump u d := by sorry
/-- Potential drop along a dart divided by edge resistance. -/
def current (U : V → ℝ) (d : Dart ι) : ℝ :=
  (U (G.tail d) - U (G.tail (G.rev d))) / resistance G d
/-- Kirchhoff balance for a unit transfer between the endpoints. -/
def UnitPotential (e : ι) (U : V → ℝ) : Prop :=
  ∀ v, ∑ d ∈ G.outgoing v, current G U d = ∑ d ∈ G.outgoing v, edgeCharge e d
/-- The outgoing mean dart potential scaled by the marked resistance. -/
def vertexPotential (e : ι) (v : V) : ℝ :=
  resistance G (e, false) * G.mean (potential G hd hc e) v
omit [DecidableEq ι] in
theorem resistance_pair (e : ι) : resistance G (e, true) = resistance G (e, false) := by sorry
theorem charge_resistance (e : ι) (d : Dart ι) : resistance G (e, false) * edgeCharge e d = resistance G d * edgeCharge e d := by sorry
theorem vertex_current (e : ι) (d : Dart ι) : current G (vertexPotential G hd hc e) d = edgeCharge e d - resistance G (e, false) * G.jump (potential G hd hc e) d := by sorry
theorem vertex_network (e : ι) : UnitPotential G e (vertexPotential G hd hc e) := by sorry
theorem diag_jump (e : ι) : H (G.fundamental hd hc) e e = 2 + G.jump (potential G hd hc e) (e, false) := by sorry
theorem diag_voltage (e : ι) :
    let U := vertexPotential G hd hc e
    let r := resistance G (e, false)
    UnitPotential G e U ∧
      H (G.fundamental hd hc) e e =
        2 + 1 / r - (U (G.tail (e, false)) - U (G.tail (e, true))) / r ^ 2 := by sorry
omit hr
theorem charge_at_vertex (e : ι) (v : V) : (∑ d ∈ G.outgoing v, edgeCharge e d) = (if G.tail (e, false) = v then 1 else 0) - (if G.tail (e, true) = v then 1 else 0) := by sorry
theorem UnitPotential.work {e : ι} {U : V → ℝ} (hU : UnitPotential G e U) (W : V → ℝ) : (∑ d, W (G.tail d) * current G U d) = W (G.tail (e, false)) - W (G.tail (e, true)) := by sorry
omit [DecidableEq ι] in
theorem work_pair (U W : V → ℝ) : 2 * (∑ d, W (G.tail d) * current G U d) = ∑ d, (W (G.tail d) - W (G.tail (G.rev d))) * (U (G.tail d) - U (G.tail (G.rev d))) / resistance G d := by sorry
theorem UnitPotential.drop_unique {e : ι} {U W : V → ℝ} (hU : UnitPotential G e U) (hW : UnitPotential G e W) : U (G.tail (e, false)) - U (G.tail (e, true)) = W (G.tail (e, false)) - W (G.tail (e, true)) := by sorry
theorem UnitPotential.power {e : ι} {U : V → ℝ} (hU : UnitPotential G e U) : 2 * (U (G.tail (e, false)) - U (G.tail (e, true))) = ∑ d, (U (G.tail d) - U (G.tail (G.rev d))) ^ 2 / resistance G d := by sorry
include hd in
theorem UnitPotential.drop_nonneg {e : ι} {U : V → ℝ} (hU : UnitPotential G e U) : 0 ≤ U (G.tail (e, false)) - U (G.tail (e, true)) := by sorry
include hd in
theorem UnitPotential.drop_zero_iff {e : ι} {U : V → ℝ} (hU : UnitPotential G e U) : U (G.tail (e, false)) - U (G.tail (e, true)) = 0 ↔ G.tail (e, false) = G.tail (e, true) := by sorry
/-- An endpoint voltage drop for unit current. -/
def EffectiveResistance (e : ι) (R : ℝ) : Prop :=
  ∃ U : V → ℝ, UnitPotential G e U ∧
    R = U (G.tail (e, false)) - U (G.tail (e, true))
include hd hc hr in
theorem effective_exists_unique (e : ι) : ∃! R, EffectiveResistance G e R := by sorry
include hr
theorem diag_resistance {e : ι} {R : ℝ} (hR : EffectiveResistance G e R) :
    let r := resistance G (e, false)
    H (G.fundamental hd hc) e e = 2 + 1 / r - R / r ^ 2 := by sorry
theorem diag_excess {e : ι} {R : ℝ} (hR : EffectiveResistance G e R) :
    let r := resistance G (e, false)
    (H (G.fundamental hd hc) e e - 2) * r ^ 2 = r - R := by sorry
include hd hc in
theorem resistance_bounds {e : ι} {R : ℝ} (hR : EffectiveResistance G e R) : 0 ≤ R ∧ R ≤ resistance G (e, false) ∧ (R = 0 ↔ G.tail (e, false) = G.tail (e, true)) ∧ (R = resistance G (e, false) ↔ Bridge G e) := by sorry
theorem diag_local_bound (e : ι) :
    let r := resistance G (e, false)
    H (G.fundamental hd hc) e e ≤ 2 + 1 / r ∧
      (H (G.fundamental hd hc) e e = 2 + 1 / r ↔
        G.tail (e, false) = G.tail (e, true)) := by sorry
include hd in
omit [DecidableEq ι] in
theorem resistance_degrees (e : ι) : resistance G (e, false) = 1 - 1 / (G.degree (G.tail (e, false)) : ℝ) - 1 / (G.degree (G.tail (e, true)) : ℝ) := by sorry
theorem diag_le_five (e : ι) : H (G.fundamental hd hc) e e ≤ 5 := by sorry
theorem diag_eq_five_iff (e : ι) : H (G.fundamental hd hc) e e = 5 ↔ G.tail (e, false) = G.tail (e, true) ∧ G.degree (G.tail (e, false)) = 3 := by sorry
theorem diag_loop_formula (e : ι) (he : G.tail (e, false) = G.tail (e, true)) : H (G.fundamental hd hc) e e = 3 + 2 / ((G.degree (G.tail (e, false)) : ℝ) - 2) := by sorry
theorem diag_network (e : ι) :
    let a := G.tail (e, false)
    let b := G.tail (e, true)
    let r := resistance G (e, false)
    ∃ U : V → ℝ, (∀ v, (∑ d ∈ G.outgoing v,
      (U v - U (G.tail (G.rev d))) / resistance G d) =
        (if a = v then 1 else 0) - (if b = v then 1 else 0)) ∧
      H (G.fundamental hd hc) e e = 2 + 1 / r - (U a - U b) / r ^ 2 := by sorry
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
theorem local_formula (hd : G.MinThree) (w : ι → ℝ) (e : ι) : laplacian G w e = ∑ b : Bool, ∑ j ∈ G.outgoing (G.tail (e,b)), (w e - w j.1) / (2 * ((G.degree (G.tail (e,b)) : ℝ) - 2)) := by sorry
variable [DecidableEq ι]
variable (hd : G.MinThree) (hc : G.Connected)
/-- The dart potential generated by a paired source. -/
def response (y : ι → ℝ) := act (G.fundamental hd hc) (duplicate y)
/-- Half the paired response after subtraction of the edge load. -/
def potential (y : ι → ℝ) (e : ι) : ℝ :=
  ((∑ b : Bool, response G hd hc y (e,b)) - y e) / 2
variable (hr : ∀ i, (G.rev i).1 = i.1) {y : ι → ℝ}
include hr
theorem potential_eq (hy : ∑ e, y e = 0) (i : Dart ι) : duplicate (potential G hd hc y) i = response G hd hc y i - G.jump (response G hd hc y) i / 2 := by sorry
theorem potential_mean (hy : ∑ e, y e = 0) (v : V) : G.mean (duplicate (potential G hd hc y)) v = G.mean (response G hd hc y) v := by sorry
theorem potential_drop (hy : ∑ e, y e = 0) (i : Dart ι) : duplicate (potential G hd hc y) i = G.mean (response G hd hc y) (G.tail i) + G.weight i * G.jump (response G hd hc y) i / 2 := by sorry
theorem L_potential (hy : ∑ e, y e = 0) : L G (potential G hd hc y) = y := by sorry
theorem bilinear {x : ι → ℝ} (hx : ∑ e, x e = 0) (hy : ∑ e, y e = 0) : -dot x (action (H (G.fundamental hd hc)) y) = 2 * dot x (potential G hd hc y) := by sorry
theorem resistance_form (hy : ∑ e, y e = 0) : -form (H (G.fundamental hd hc)) y = 2 * dot y (potential G hd hc y) := by sorry
/-- The negative matrix action centered at its coordinate mean. -/
def curvature (y : ι → ℝ) (e : ι) : ℝ :=
  (∑ j, action (H (G.fundamental hd hc)) y j) / (Fintype.card ι : ℝ) -
    action (H (G.fundamental hd hc)) y e
theorem laplacian_curvature (hy : ∑ e, y e = 0) : laplacian G (curvature G hd hc y) = y := by sorry
theorem curvature_laplacian (hy : ∑ e, y e = 0) : curvature G hd hc (laplacian G y) = y := by sorry
omit hr in
theorem sum_potential (hy : ∑ e, y e = 0) : ∑ e, potential G hd hc y e = 0 := by sorry
theorem curvature_potential (hy : ∑ e, y e = 0) : curvature G hd hc y = fun e => 2 * potential G hd hc y e := by sorry
theorem unique_solution (hy : ∑ e, y e = 0) {w : ι → ℝ} (hw : ∑ e, w e = 0) : laplacian G w = y ↔ w = curvature G hd hc y := by sorry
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
theorem sum_move [AddCommGroup K] [One K] (x : ι → K) (e f : ι) : (∑ i, move x e f i) = ∑ i, x i := by sorry
omit [Fintype ι] in
theorem move_of_ne [AddCommGroup K] [One K] (x : ι → K) {e f i : ι} (he : i ≠ e) (hf : i ≠ f) : move x e f i = x i := by sorry
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-- Total mass times the diagonal pairing plus half the resistance quadratic. -/
def Q (h : ι → K) (R : ι → ι → K) (x : ι → K) : K :=
  (∑ i, x i) * dot h x + form R x / 2
variable {R : ι → ι → K} {h x : ι → K} {e f : ι}
variable (hsym : ∀ i j, R i j = R j i) (hdiag : ∀ i, R i i = 0)
omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem dot_direction (y : ι → K) (e f : ι) : dot (direction e f) y = y f - y e := by sorry
omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem dot_move (h x : ι → K) (e f : ι) : dot h (move x e f) = dot h x + (h f - h e) := by sorry
include hsym hdiag
omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem form_direction (e f : ι) : form R (direction e f) = -2 * R f e := by sorry
theorem gain (h x : ι → K) (e f : ι) : Q h R (move x e f) - Q h R x = (∑ j, x j) * (h f - h e) + (∑ j, (R f j - R e j) * x j) - R f e := by sorry
variable {S : Finset ι}
variable (hout : ∀ j, j ∉ S → R f j - R e j = R f e)
variable (hin : ∀ j ∈ S, -R f e ≤ R f j - R e j)
include hout in
theorem gain_remainder (h x : ι → K) : Q h R (move x e f) - Q h R x = (∑ j, x j) * (h f - h e) + ((∑ j, x j) - 2 * (∑ j ∈ S, x j) - 1) * R f e + ∑ j ∈ S, ((R f j - R e j) + R f e) * x j := by sorry
include hout hin in
theorem gain_bound (h : ι → K) (hx : ∀ i, 0 ≤ x i) : (∑ j, x j) * (h f - h e) + ((∑ j, x j) - 2 * (∑ j ∈ S, x j) - 1) * R f e ≤ Q h R (move x e f) - Q h R x := by sorry
omit hsym hdiag [DecidableEq ι] in
theorem bound_pos (hx : ∀ i, 0 ≤ x i) (he : 2 ≤ x e) (hside : (∑ j ∈ S, x j) ≤ ((∑ j, x j) - x e) / 2) (hh : h e ≤ h f) (hpos : 0 < R f e) : 0 < (∑ j, x j) * (h f - h e) + ((∑ j, x j) - 2 * (∑ j ∈ S, x j) - 1) * R f e := by sorry
include hout hin in
theorem transfer_gain (hx : ∀ i, 0 ≤ x i) (he : 2 ≤ x e)
    (hside : (∑ j ∈ S, x j) ≤ ((∑ j, x j) - x e) / 2)
    (hh : h e ≤ h f) (hpos : 0 < R f e) :
    let m := ∑ j, x j
    let s := ∑ j ∈ S, x j
    0 < m * (h f - h e) + (m - 2 * s - 1) * R f e ∧
      m * (h f - h e) + (m - 2 * s - 1) * R f e ≤ Q h R (move x e f) - Q h R x := by sorry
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
omit [DecidableEq ι] in
theorem Q_eq_form {H : ι → ι → K} (hrep : ∀ i j, 2 * H i j = h i + h j + R i j) (x : ι → K) : Q h R x = form H x := by sorry
include hsym hdiag hout hin in
theorem form_gain {H : ι → ι → K} (hrep : ∀ i j, 2 * H i j = h i + h j + R i j) (hx : ∀ i, 0 ≤ x i) (he : 2 ≤ x e) (hside : (∑ j ∈ S, x j) ≤ ((∑ j, x j) - x e) / 2) (hh : h e ≤ h f) (hpos : 0 < R f e) : form H x < form H (move x e f) := by sorry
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
include hd hc hr in
theorem edge_exists (e f : ι) : ∃ r, EdgeOhms G e f r := by sorry
include hd hc hr in
theorem edge_value {e f : ι} {r : ℝ} (he : EdgeOhms G e f r) :
    let M := H (G.fundamental hd hc)
    r = 2*M e f - M e e - M f f := by sorry
omit [DecidableEq ι] [DecidableEq V] in
theorem sum_identity (M R : ι → ι → ℝ) (h x : ι → ℝ) (he : ∀ i j, 2*M i j = h i + h j + R i j) : form M x = Transfer.Q h R x := by sorry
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
theorem sum_p (u : ι → K) : ∑ i, D.p u i = 1 := by sorry
theorem maximum_principle {s : Finset ι} (hs : s ≠ Finset.univ) {u : ι → K} (hout : ∀ i, i ∉ s → 0 ≤ u i) (hin : ∀ i ∈ s, 0 ≤ D.L u i) : ∀ i, 0 ≤ u i := by sorry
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
theorem step_inside (i : ι) (hi : i ∈ S.step.removed) : D.L (fun j => S.step.u j - S.u j) i = -D.p S.u i := by sorry
theorem step_mono (i : ι) : S.u i ≤ S.step.u i := by sorry
theorem step_outside (i : ι) (hi : i ∉ S.step.removed) : D.p S.step.u i ≤ D.p S.u i := by sorry
theorem step_strict (i : ι) (hi : D.p S.u i < 0) : S.u i < S.step.u i := by sorry
end State
variable (D)
/-- The iterate after a given number of simultaneous updates. -/
noncomputable def run : ℕ → D.State
  | 0 => D.initial
  | n + 1 => (run n).step
theorem persistent {n m : ℕ} (hnm : n ≤ m) : (D.run n).removed ⊆ (D.run m).removed := by sorry
theorem permanently_zero {i : ι} {n m : ℕ} (hi : D.p (D.run n).u i < 0) (hnm : n < m) : D.p (D.run m).u i = 0 := by sorry
theorem support (n : ℕ) (i : ι) : i ∈ (D.run n).removed ↔ 0 < (D.run n).u i := by sorry
/-- Nonnegative complementary potential and residual for the initial load. -/
def Solves (u : ι → K) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ D.p u i) ∧ ∀ i, u i * D.p u i = 0
theorem termination : ∃ n ≤ Fintype.card ι - 1, D.Solves (D.run n).u ∧ ∀ j < n, ∃ i, D.p (D.run j).u i < 0 := by sorry
theorem support_bound {n : ℕ} (h : ∀ j < n, ∃ i, D.p (D.run j).u i < 0) : n ≤ (D.run n).removed.card := by sorry
theorem surviving_mass {u : ι → K} (hu : D.Solves u) (i : ι) (hi : 0 < D.p u i) : D.p u i ≤ D.a i := by sorry
theorem dirichlet_compare {s : Finset ι} (hs : s ≠ Finset.univ) {u v : ι → K} (hb : ∀ i, i ∉ s → u i ≤ v i) (hf : ∀ i ∈ s, D.L u i ≤ D.L v i) : ∀ i, u i ≤ v i := by sorry
theorem dirichlet_unique {s : Finset ι} (hs : s ≠ Finset.univ) {u v : ι → K} (hb : ∀ i, i ∉ s → u i = v i) (hf : ∀ i ∈ s, D.L u i = D.L v i) : u = v := by sorry
theorem least {u v : ι → K} (hu : D.Solves u) (hv : ∀ i, 0 ≤ v i) (hp : ∀ i, 0 ≤ D.p v i) : ∀ i, u i ≤ v i := by sorry
theorem unique {u v : ι → K} (hu : D.Solves u) (hv : D.Solves v) : u = v := by sorry
theorem stationary {n m : ℕ} (hn : D.Solves (D.run n).u) (hnm : n ≤ m) : (D.run m).u = (D.run n).u := by sorry
theorem terminal : D.Solves (D.run (Fintype.card ι - 1)).u ∧ ∀ v, D.Solves v → v = (D.run (Fintype.card ι - 1)).u := by sorry
/-- A complementary solution with both unknowns specified for an arbitrary load. -/
structure Pair (f u p : ι → K) : Prop where
  potential : ∀ i, 0 ≤ u i
  residual : ∀ i, 0 ≤ p i
  equation : ∀ i, p i = f i + D.L u i
  complementary : ∀ i, u i * p i = 0
variable {D} {f g u v p q : ι → K}
theorem Pair.sum (h : D.Pair f u p) : ∑ i, p i = ∑ i, f i := by sorry
theorem Pair.increment (h : D.Pair f u p) (h' : D.Pair g v q) (hfg : ∀ i, f i ≤ g i) (hg : 0 < ∑ i, g i) (i : ι) (hi : 0 < p i) : g i - f i ≤ q i - p i := by sorry
theorem Pair.compare (h : D.Pair f u p) (h' : D.Pair g v q) (hfg : ∀ i, f i ≤ g i) (hg : 0 < ∑ i, g i) : (∀ i, v i ≤ u i) ∧ (∀ i, p i ≤ q i) ∧ ∀ i, 0 < p i → g i - f i ≤ q i - p i := by sorry
theorem Pair.unique (h : D.Pair f u p) (h' : D.Pair f v q) (hf : 0 < ∑ i, f i) : u = v ∧ p = q := by sorry
/-- A signed affine load as a function of the lower-bound parameter. -/
def load (ρ b : ι → K) (t : K) (i : ι) : K := ρ i - t * b i
theorem Pair.nested {ρ b : ι → K} {s t : K} (hs : D.Pair (load ρ b s) u p) (ht : D.Pair (load ρ b t) v q) (hb : ∀ i, 0 < b i) (hst : s < t) (hm : 0 < ∑ i, load ρ b s i) : (∀ i, u i ≤ v i) ∧ (∀ i, q i ≤ p i) ∧ (∀ i, 0 < q i → 0 < p i ∧ q i < p i ∧ (t - s) * b i ≤ p i - q i) ∧ (∀ i, p i = 0 → q i = 0) ∧ ∀ i, 0 < u i → 0 < v i := by sorry
/-- An affine interpolation of two vectors. -/
def blend (r : K) (x y : ι → K) (i : ι) : K := (1 - r) * x i + r * y i
theorem Pair.interpolate (h : D.Pair f u p) (h' : D.Pair g v q) (hface : ∀ i, (u i = 0 ∧ v i = 0) ∨ (p i = 0 ∧ q i = 0)) {r : K} (hr : 0 ≤ r) (hr' : r ≤ 1) : D.Pair (blend r f g) (blend r u v) (blend r p q) := by sorry
theorem Pair.interpolate_load {ρ b : ι → K} {s t : K} (hs : D.Pair (load ρ b s) u p) (ht : D.Pair (load ρ b t) v q) (hpin : ∀ i, p i = 0 ↔ q i = 0) {r : K} (hr : 0 ≤ r) (hr' : r ≤ 1) : D.Pair (load ρ b ((1 - r) * s + r * t)) (blend r u v) (blend r p q) := by sorry
theorem exists_pair (D : Data ι K) (f : ι → K) (hf : 0 < ∑ i, f i) : ∃ u p, D.Pair f u p := by sorry
theorem Pair.affine_interval {ρ b : ι → K} {s t z : K} {w r : ι → K} (hs : D.Pair (load ρ b s) u p) (ht : D.Pair (load ρ b t) v q) (hz : D.Pair (load ρ b z) w r) (hpin : ∀ i, p i = 0 ↔ q i = 0) (hst : s < t) (hsz : s ≤ z) (hzt : z ≤ t) (hm : 0 < ∑ i, load ρ b z i) : w = blend ((z - s) / (t - s)) u v ∧ r = blend ((z - s) / (t - s)) p q := by sorry
end Data
end Kemeny.Obstacle
end ObstacleSource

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
theorem normalized_legal (h : normalized cls loop rep l) : legal cls loop l := by sorry
include hrep in
theorem normalize (h : legal cls loop l) : ∃ σ : E ≃ E, (∀ i, cls (σ i) = cls i) ∧ normalized cls loop rep (l ∘ σ) := by sorry
theorem legal_iff (hrep' : ∀ c, cls (rep c) = c) : legal cls loop l ↔ ∃ σ : E ≃ E, (∀ i, cls (σ i) = cls i) ∧ normalized cls loop rep (l ∘ σ) := by sorry
end Parallel
theorem coordinate (a b u v : ℤ) (k : ℕ) (hk : (a - b).natAbs < k) : a + k * u = b + k * v ↔ a = b ∧ u = v := by sorry
theorem stable {E F : Type*} [Fintype E] [Fintype F] (S : Set (E ≃ F)) (a u : E → ℤ) (b v : F → ℤ) (k : ℕ) (hk : (Finset.univ : Finset (E × F)).sup (fun p => (a p.1 - b p.2).natAbs) < k) : (∃ σ ∈ S, ∀ i, a i + k * u i = b (σ i) + k * v (σ i)) ↔ (∃ σ ∈ S, ∀ i, a i = b (σ i) ∧ u i = v (σ i)) := by sorry
end Kemeny.Orbit
end OrbitSource

noncomputable section SymmetrySource
namespace Kemeny.Symmetry
open FirstHit Doubling Offsets Support
variable {D E V : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]
variable (G : DartGraph D V) (hd : G.MinThree) (hc : G.Connected)
theorem relabel (σ : Equiv.Perm D) (hk : ∀ i j, G.kernel (σ i) (σ j) = G.kernel i j) : ∀ i j, G.fundamental hd hc (σ i) (σ j) = G.fundamental hd hc i j := by sorry
variable [Fintype E] [DecidableEq E]
theorem invariant (F : Dart E → Dart E → ℝ) (σ : Equiv.Perm (Dart E)) (τ : Equiv.Perm E) (hdart : ∀ d, (σ d).1 = τ d.1) (hf : ∀ i j, F (σ i) (σ j) = F i j) (x : E → ℝ) : form (H F) (x ∘ τ) = form (H F) x := by sorry
theorem fixes (G' : DartGraph (Dart E) V) (h3 : G'.MinThree) (hconn : G'.Connected) (hr : ∀ d, (G'.rev d).1 = d.1) (σ : Equiv.Perm (Dart E)) (τ : Equiv.Perm E) (hdart : ∀ d, (σ d).1 = τ d.1) (hk : ∀ i j, G'.kernel (σ i) (σ j) = G'.kernel i j) (p : E → ℝ) (hp : simplex p) (hm : ∀ x, simplex x → form (H (G'.fundamental h3 hconn)) x ≤ form (H (G'.fundamental h3 hconn)) p) : p ∘ τ = p := by sorry
end Kemeny.Symmetry
end SymmetrySource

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
theorem exchange (hs : ∀ i j, H i j = H j i) (opt : Best H b m x) (i j : ι) (hi : b i < x i) : action H x j ≤ action H x i := by sorry
theorem stationary [Nonempty ι] (hs : ∀ i j, H i j = H j i) (opt : Best H b m x) : ∃ c, Stationary H b x c := by sorry
theorem expansion (hs : ∀ i j, H i j = H j i) (x y : ι → ℝ) : form H y = form H x + 2 * dot (fun i => y i - x i) (action H x) + form H (fun i => y i - x i) := by sorry
theorem tangent {c : ℝ} (st : Stationary H b x c) {y : ι → ℝ} (hy : ∑ i, y i = ∑ i, x i) (hb : ∀ i, b i ≤ y i) : dot (fun i => y i - x i) (action H x) ≤ 0 ∧ ((∀ i, x i ≤ b i → y i = x i) → dot (fun i => y i - x i) (action H x) = 0) := by sorry
theorem sufficient (hs : ∀ i j, H i j = H j i) (hc : Support.Curved H) {c : ℝ} (st : Stationary H b x c) (hx : ∑ i, x i = m) (hb : ∀ i, b i ≤ x i) : Best H b m x := by sorry
variable {B : ι → ℤ} {M : ℕ}
/-- Coordinate floors with optional upward rounding at nonintegral coordinates. -/
def Rounded (x : ι → ℝ) (z : ι → ℤ) : Prop :=
  ∀ i, z i = ⌊x i⌋ ∨ (z i = ⌊x i⌋ + 1 ∧ (⌊x i⌋ : ℝ) < x i)
theorem round_exists (hx : ∑ i, x i = (M : ℝ)) (hb : ∀ i, (B i : ℝ) ≤ x i) : ∃ z, admissible B M z ∧ Rounded x z := by sorry
theorem bound [Nonempty ι] (hs : ∀ i j, H i j = H j i) (hc : Support.Curved H) (opt : Best H (liftInt B) M x) {z l : ι → ℤ} (hz : admissible B M z) (hr : Rounded x z) (hl : maximizes H B M l) : (∑ i, ((l i : ℝ) - x i)^2) ≤ 3 * (-form H (fun i => (z i : ℝ) - x i)) := by sorry
end Kemeny.Radius
end RadiusSource
