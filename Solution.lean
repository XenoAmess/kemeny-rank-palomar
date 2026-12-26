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

noncomputable section EnergySource
/-!
# Energy of the nonbacktracking chain

A vertex may have loops or parallel edges. A loop contributes two distinct
darts with the same tail. Only vertices incident to a dart need a degree bound.
All sums use counting measure on darts.
-/


namespace Kemeny

/-- The head of a dart is the tail of its reverse. -/
structure DartGraph (D V : Type*) where
  tail : D → V
  rev : Equiv.Perm D
  invol : Function.Involutive rev
  fixedFree : ∀ i, rev i ≠ i

namespace DartGraph

variable {D V : Type*} [Fintype D] [DecidableEq V] (G : DartGraph D V)

def outgoing (v : V) : Finset D := Finset.univ.filter fun i => G.tail i = v

def degree (v : V) : ℕ := (G.outgoing v).card

def MinThree : Prop := ∀ i, 3 ≤ G.degree (G.tail i)

def mean (u : D → ℝ) (v : V) : ℝ :=
  (∑ i ∈ G.outgoing v, u i) / (G.degree v : ℝ)

/-- The scaled deviation from the mean at the tail. -/
def jump (u : D → ℝ) (i : D) : ℝ :=
  (G.degree (G.tail i) : ℝ) / ((G.degree (G.tail i) : ℝ) - 1) *
    (u i - G.mean u (G.tail i))

def weight (i : D) : ℝ :=
  ((G.degree (G.tail i) : ℝ) - 2) / (G.degree (G.tail i) : ℝ)

theorem degree_ge (hd : G.MinThree) (i : D) :
    3 ≤ (G.degree (G.tail i) : ℝ) := by
  exact_mod_cast hd i

theorem weight_ge (hd : G.MinThree) (i : D) : 1 / 3 ≤ G.weight i := by
  have h := G.degree_ge hd i
  unfold weight
  apply (le_div_iff₀ (by linarith : (0 : ℝ) < G.degree (G.tail i))).mpr
  linarith

/-- Centering holds on each tail fiber, including the empty fiber. -/
theorem sum_jump (u : D → ℝ) (v : V) :
    ∑ i ∈ G.outgoing v, G.jump u i = 0 := by
  by_cases he : G.outgoing v = ∅
  · simp [he]
  have hdeg : (G.degree v : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp he)
  calc
    _ = ∑ i ∈ G.outgoing v, (G.degree v : ℝ) / ((G.degree v : ℝ) - 1) *
        (u i - G.mean u v) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [jump, (Finset.mem_filter.mp hi).2]
    _ = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      change _ * ((∑ i ∈ G.outgoing v, u i) - (G.degree v : ℝ) * G.mean u v) = 0
      rw [mean, mul_div_cancel₀ _ hdeg, sub_self, mul_zero]

/-- Any function with zero sum on each tail fiber is orthogonal to
every function of the tail. -/
theorem sum_tail_mul {z : D → ℝ} (h0 : ∀ v, ∑ i ∈ G.outgoing v, z i = 0) (f : V → ℝ) :
    ∑ i, f (G.tail i) * z i = 0 := by
  have hm : ∀ i ∈ (Finset.univ : Finset D), G.tail i ∈ Finset.univ.image G.tail :=
    fun _ hi => Finset.mem_image_of_mem G.tail hi
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_eq_zero fun v _ => ?_
  change (∑ i ∈ G.outgoing v, f (G.tail i) * z i) = 0
  calc
    _ = ∑ i ∈ G.outgoing v, f v * z i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    _ = 0 := by rw [← Finset.mul_sum, h0 v, mul_zero]

variable [DecidableEq D]

/-- Uniform average over all outgoing darts at the head except the reverse. -/
def transition (u : D → ℝ) (i : D) : ℝ :=
  (∑ j ∈ (G.outgoing (G.tail (G.rev i))).erase (G.rev i), u j) /
    ((G.degree (G.tail (G.rev i)) : ℝ) - 1)

theorem transition_rev (hd : G.MinThree) (u : D → ℝ) (i : D) :
    G.transition u (G.rev i) = u i - G.jump u i := by
  have hi : i ∈ G.outgoing (G.tail i) := by simp [outgoing]
  have hd3 := G.degree_ge hd i
  have hd0 : (G.degree (G.tail i) : ℝ) ≠ 0 := by linarith
  have hd1 : (G.degree (G.tail i) : ℝ) - 1 ≠ 0 := by linarith
  rw [transition, G.invol i, Finset.sum_erase_eq_sub hi, jump, mean]
  field_simp
  ring

private theorem scalar_loss (x m d : ℝ) (hd : 3 ≤ d) :
    let h := d / (d - 1) * (x - m)
    x ^ 2 - (x - h) ^ 2 = (d - 2) / d * h ^ 2 + 2 * m * h := by
  have hd0 : d ≠ 0 := by linarith
  have hd1 : d - 1 ≠ 0 := by linarith
  dsimp
  field_simp
  ring

/-- Exact squared-norm loss. Reversal preserves counting measure. -/
theorem norm_loss (hd : G.MinThree) (u : D → ℝ) :
    (∑ i, u i ^ 2) - (∑ i, G.transition u i ^ 2) =
      ∑ i, G.weight i * G.jump u i ^ 2 := by
  have hr : (∑ i, G.transition u (G.rev i) ^ 2) = ∑ i, G.transition u i ^ 2 :=
    Equiv.sum_comp G.rev (fun i => G.transition u i ^ 2)
  rw [← hr, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ i, (G.weight i * G.jump u i ^ 2 +
        2 * G.mean u (G.tail i) * G.jump u i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [G.transition_rev hd]
      exact scalar_loss (u i) (G.mean u (G.tail i)) _ (G.degree_ge hd i)
    _ = _ := by
      rw [Finset.sum_add_distrib, G.sum_tail_mul (G.sum_jump u) (fun v => 2 * G.mean u v),
        add_zero]

variable {u z : D → ℝ}

theorem two_mul_residual (hd : G.MinThree) (hz : ∀ i, z i = u i - G.transition u i)
    (hs : ∀ i, z (G.rev i) = z i) (i : D) :
    2 * z i = G.jump u i + G.jump u (G.rev i) := by
  have hr := G.transition_rev hd u (G.rev i)
  rw [G.invol i] at hr
  linarith only [hr, G.transition_rev hd u i, hz i, hz (G.rev i), hs i]

theorem sum_sq_jump (hd : G.MinThree) (hz : ∀ i, z i = u i - G.transition u i)
    (hs : ∀ i, z (G.rev i) = z i) :
    (∑ i, G.jump u i ^ 2) = (∑ i, z i ^ 2) +
      (1 / 4) * ∑ i, (G.jump u i - G.jump u (G.rev i)) ^ 2 := by
  have hr : (∑ i, G.jump u (G.rev i) ^ 2) = ∑ i, G.jump u i ^ 2 :=
    Equiv.sum_comp G.rev (fun i => G.jump u i ^ 2)
  calc
    _ = (1 / 2) * ((∑ i, G.jump u i ^ 2) + ∑ i, G.jump u (G.rev i) ^ 2) := by
      rw [hr]
      ring
    _ = _ := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have he := congrArg (fun x : ℝ => x ^ 2) (G.two_mul_residual hd hz hs i)
      linarith only [he]

/-- The two exact remainder terms separate variation in the degree
from variation under reversal. -/
theorem energy_decomposition (hd : G.MinThree) (hz : ∀ i, z i = u i - G.transition u i)
    (hs : ∀ i, z (G.rev i) = z i) :
    (∑ i, z i * u i) - (1 / 2) * (∑ i, z i ^ 2) =
      (1 / 6) * (∑ i, z i ^ 2) +
      (1 / 2) * (∑ i, (G.weight i - 1 / 3) * G.jump u i ^ 2) +
      (1 / 24) * (∑ i, (G.jump u i - G.jump u (G.rev i)) ^ 2) := by
  have hEnergy : 2 * (∑ i, z i * u i) - (∑ i, z i ^ 2) =
      (∑ i, u i ^ 2) - (∑ i, G.transition u i ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz]
    ring
  have hWeight : (∑ i, (G.weight i - 1 / 3) * G.jump u i ^ 2) =
      (∑ i, G.weight i * G.jump u i ^ 2) - (1 / 3) * (∑ i, G.jump u i ^ 2) := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [G.norm_loss hd u] at hEnergy
  rw [hWeight, G.sum_sq_jump hd hz hs]
  linarith only [hEnergy]

theorem energy_lower_bound (hd : G.MinThree) (hz : ∀ i, z i = u i - G.transition u i)
    (hs : ∀ i, z (G.rev i) = z i) :
    (1 / 6) * (∑ i, z i ^ 2) ≤ (∑ i, z i * u i) - (1 / 2) * (∑ i, z i ^ 2) := by
  have hw : 0 ≤ ∑ i, (G.weight i - 1 / 3) * G.jump u i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (G.weight_ge hd i)) (sq_nonneg _)
  have hr : 0 ≤ ∑ i, (G.jump u i - G.jump u (G.rev i)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [G.energy_decomposition hd hz hs]
  linarith only [hw, hr]

theorem energy_pos (hd : G.MinThree) (hz : ∀ i, z i = u i - G.transition u i)
    (hs : ∀ i, z (G.rev i) = z i) (hne : z ≠ 0) :
    0 < (∑ i, z i * u i) - (1 / 2) * (∑ i, z i ^ 2) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hp : 0 < ∑ j, z j ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  exact lt_of_lt_of_le (mul_pos (by norm_num) hp) (G.energy_lower_bound hd hz hs)

private theorem sum_residual_mul_jump (hd : G.MinThree)
    (hz : ∀ i, z i = u i - G.transition u i) (hs : ∀ i, z (G.rev i) = z i) :
    ∑ i, z i * G.jump u i = ∑ i, z i ^ 2 := by
  have hr : (∑ i, z i * G.jump u (G.rev i)) = ∑ i, z i * G.jump u i := by
    simpa only [hs] using Equiv.sum_comp G.rev (fun i => z i * G.jump u i)
  calc
    _ = (1 / 2) * ((∑ i, z i * G.jump u i) + ∑ i, z i * G.jump u (G.rev i)) := by
      rw [hr]
      ring
    _ = _ := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_add, ← G.two_mul_residual hd hz hs i]
      ring

/-- The equality criterion depends only on the symmetric residual.
Both ends of every edge in its support must have degree three. -/
theorem energy_eq_iff (hd : G.MinThree) (hz : ∀ i, z i = u i - G.transition u i)
    (hs : ∀ i, z (G.rev i) = z i) :
    (∑ i, z i * u i) - (1 / 2) * (∑ i, z i ^ 2) = (1 / 6) * (∑ i, z i ^ 2) ↔
    (∀ v, ∑ i ∈ G.outgoing v, z i = 0) ∧ (∀ i, z i ≠ 0 → G.degree (G.tail i) = 3) := by
  constructor
  · intro he
    rw [G.energy_decomposition hd hz hs] at he
    have hw : ∀ i ∈ (Finset.univ : Finset D), 0 ≤ (G.weight i - 1 / 3) * G.jump u i ^ 2 :=
      fun i _ => mul_nonneg (sub_nonneg.mpr (G.weight_ge hd i)) (sq_nonneg _)
    have hr : ∀ i ∈ (Finset.univ : Finset D), 0 ≤ (G.jump u i - G.jump u (G.rev i)) ^ 2 :=
      fun _ _ => sq_nonneg _
    have hw0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp
      (by linarith only [he, Finset.sum_nonneg hw, Finset.sum_nonneg hr])
    have hr0 := (Finset.sum_eq_zero_iff_of_nonneg hr).mp
      (by linarith only [he, Finset.sum_nonneg hw, Finset.sum_nonneg hr])
    have hj (i : D) : G.jump u i = z i := by
      have hjr := eq_of_sub_eq_zero (sq_eq_zero_iff.mp (hr0 i (Finset.mem_univ i)))
      linarith only [hjr, G.two_mul_residual hd hz hs i]
    constructor
    · intro v
      simpa only [hj] using G.sum_jump u v
    · intro i hi
      have hw' := hw0 i (Finset.mem_univ i)
      rw [hj] at hw'
      have ha := eq_of_sub_eq_zero ((mul_eq_zero.mp hw').resolve_right (pow_ne_zero 2 hi))
      have h3 := G.degree_ge hd i
      rw [weight, div_eq_iff (by linarith : (G.degree (G.tail i) : ℝ) ≠ 0)] at ha
      have heq : (G.degree (G.tail i) : ℝ) = 3 := by linarith only [ha]
      exact_mod_cast heq
  · rintro ⟨h0, h3⟩
    have hsum : (∑ i, z i * u i) =
        (2 / 3) * (∑ i, z i * G.jump u i) + ∑ i, G.mean u (G.tail i) * z i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : z i = 0
      · simp [hi]
      · rw [jump, h3 i hi]
        push_cast
        ring
    rw [hsum, G.sum_tail_mul h0, G.sum_residual_mul_jump hd hz hs]
    ring

private def flipDart (i : Fin 6) : Fin 6 := ⟨(i.val + 3) % 6, Nat.mod_lt _ (by decide)⟩

private theorem flipDart_invol : ∀ i, flipDart (flipDart i) = i := by decide

/-- Two vertices joined by three parallel edges. -/
private def theta : DartGraph (Fin 6) Bool where
  tail i := decide (i.val < 3)
  rev := ⟨flipDart, flipDart, flipDart_invol, flipDart_invol⟩
  invol := flipDart_invol
  fixedFree := by decide

/-- A nonzero equality case on the cubic graph with three parallel edges.
The two copies of each edge receive the same value. -/
theorem energy_sharp :
    ∃ (G : DartGraph (Fin 6) Bool) (u z : Fin 6 → ℝ),
      G.MinThree ∧ (∀ i, z i = u i - G.transition u i) ∧ (∀ i, z (G.rev i) = z i) ∧
      z ≠ 0 ∧ (∑ i, z i * u i) - (1 / 2) * (∑ i, z i ^ 2) = (1 / 6) * (∑ i, z i ^ 2) := by
  let u : Fin 6 → ℝ := fun i => if i.val % 3 = 0 then 2 else -1
  let z := theta.jump u
  have hdeg : ∀ v, theta.degree v = 3 := by decide
  have hd : theta.MinThree := fun i => (hdeg (theta.tail i)).ge
  have hout : ∀ v, theta.outgoing v = if v then {0, 1, 2} else {3, 4, 5} := by decide
  have hm (v : Bool) : theta.mean u v = 0 := by
    cases v <;> norm_num [mean, hout, hdeg, u, Finset.sum_insert]
  have hflip : ∀ i, (theta.rev i).val % 3 = i.val % 3 := by decide
  have hu (i : Fin 6) : u (theta.rev i) = u i := by simp only [u, hflip]
  have hs (i : Fin 6) : z (theta.rev i) = z i := by simp only [z, jump, hm, hdeg, hu]
  have hz (i : Fin 6) : z i = u i - theta.transition u i := by
    have h := theta.transition_rev hd u (theta.rev i)
    rw [theta.invol i, hu, show theta.jump u (theta.rev i) = z i from hs i] at h
    linarith only [h]
  refine ⟨theta, u, z, hd, hz, hs, ?_, (theta.energy_eq_iff hd hz hs).mpr
    ⟨theta.sum_jump u, fun i _ => hdeg (theta.tail i)⟩⟩
  intro he
  have h := congrFun he 0
  norm_num [z, jump, hdeg, hm, u] at h


end DartGraph
end Kemeny
end EnergySource

noncomputable section FirstHitSource
/-!
# First passage on a chain with positive integral segment lengths

We use the finite-state backward transition operator. The hitting time has
value zero at its target. Its expectation is the supremum of the finite
tail sums, with survival evaluated by the actual one-step operator.
-/


namespace Kemeny.FirstHit

/-- A finite Markov chain represented by its operator on observables. -/
structure Chain (S : Type*) where
  step : (S → ℝ) → S → ℝ
  const (a : ℝ) (s : S) : step (fun _ => a) s = a
  mono {f g : S → ℝ} (h : ∀ s, f s ≤ g s) (s : S) : step f s ≤ step g s
  add (f g : S → ℝ) (s : S) : step (fun r => f r + g r) s = step f s + step g s
  scale (a : ℝ) (f : S → ℝ) (s : S) : step (fun r => a * f r) s = a * step f s

namespace Chain

variable {S : Type*} [DecidableEq S] (C : Chain S) (t : S)

/-- Probability of avoiding the target through time n, starting at time zero. -/
def survival : ℕ → S → ℝ
  | 0, s => if s = t then 0 else 1
  | n + 1, s => if s = t then 0 else C.step (survival n) s

/-- Expected hitting time truncated at n. -/
def trunc (n : ℕ) (s : S) : ℝ := ∑ k ∈ Finset.range n, C.survival t k s

/-- Real-valued tail-sum formula. `Solves.isLUB` establishes boundedness
and identifies the supremum whenever the first-step equations have a solution. -/
def meanHit (s : S) : ℝ := sSup (Set.range fun n => C.trunc t n s)

theorem trunc_zero (s : S) : C.trunc t 0 s = 0 := by simp [trunc]

theorem trunc_succ (n : ℕ) (s : S) :
    C.trunc t (n + 1) s = if s = t then 0 else 1 + C.step (C.trunc t n) s := by
  by_cases hs : s = t
  · subst s
    rw [ite_eq_left rfl]
    apply Finset.sum_eq_zero
    intro k _
    cases k <;> simp [survival]
  rw [ite_eq_right hs]
  induction n with
  | zero =>
    have h0 : C.trunc t 0 = fun _ => 0 := funext (C.trunc_zero t)
    rw [h0, C.const]
    simp [trunc, survival, hs]
  | succ n ih =>
    have he (m : ℕ) : C.trunc t (m + 1) =
        fun r => C.trunc t m r + C.survival t m r := by
      funext r
      exact Finset.sum_range_succ _ _
    rw [he (n + 1)]
    dsimp only
    rw [ih, survival, ite_eq_right hs, he n, C.add, add_assoc]

theorem survival_nonneg (n : ℕ) (s : S) : 0 ≤ C.survival t n s := by
  induction n generalizing s with
  | zero => simp [survival]; split <;> simp
  | succ n ih =>
    rw [survival]
    split
    · exact le_rfl
    · simpa only [C.const] using C.mono (f := fun _ => 0) ih s

theorem trunc_nonneg (n : ℕ) (s : S) : 0 ≤ C.trunc t n s :=
  Finset.sum_nonneg fun k _ => C.survival_nonneg t k s

theorem survival_decreasing (s : S) : Antitone (fun n => C.survival t n s) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing s with
  | zero =>
    have h₀ : ∀ r, C.survival t 0 r ≤ 1 := by
      intro r
      rw [survival]
      split <;> simp
    rw [survival, survival]
    split
    · exact le_rfl
    · simpa only [C.const] using C.mono (g := fun _ => 1) h₀ s
  | succ n ih =>
    rw [survival, survival]
    split
    · exact le_rfl
    · exact C.mono ih s

/-- Mass at time n, including the atom at zero for an initial hit. -/
def first : ℕ → S → ℝ
  | 0, s => if s = t then 1 else 0
  | n + 1, s => if s = t then 0 else C.step (first n) s

theorem first_nonneg (n : ℕ) (s : S) : 0 ≤ C.first t n s := by
  induction n generalizing s with
  | zero => rw [first]; split <;> simp
  | succ n ih =>
    rw [first]
    split
    · exact le_rfl
    · simpa only [C.const] using C.mono (f := fun _ => 0) ih s

theorem first_survival (n : ℕ) (s : S) :
    C.first t (n + 1) s + C.survival t (n + 1) s = C.survival t n s := by
  induction n generalizing s with
  | zero =>
    have h : (fun r => C.first t 0 r + C.survival t 0 r) = fun _ => 1 := by
      funext r
      simp only [first, survival]
      split <;> simp
    rw [first, survival, survival]
    split
    · exact add_zero _
    · rw [← C.add, h, C.const]
  | succ n ih =>
    have h := funext ih
    rw [first, survival, survival]
    split
    · exact add_zero _
    · rw [← C.add, h]

theorem mass_survival (n : ℕ) (s : S) :
    (∑ k ∈ Finset.range (n + 1), C.first t k s) + C.survival t n s = 1 := by
  induction n with
  | zero => rw [Finset.sum_range_succ, first, survival]; split <;> simp
  | succ n ih => rw [Finset.sum_range_succ, add_assoc, C.first_survival, ih]

theorem moment_survival (n : ℕ) (s : S) :
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) * C.first t k s) +
      n * C.survival t n s = C.trunc t n s := by
  unfold trunc
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun k => C.survival t k s), Nat.cast_succ]
    linarith only [ih, congrArg (fun r => ((n : ℝ) + 1) * r) (C.first_survival t n s)]

def Solves (h : S → ℝ) : Prop :=
  h t = 0 ∧ ∀ s, s ≠ t → h s = 1 + C.step h s

variable [Fintype S] {C t} {h : S → ℝ}

theorem Solves.nonneg (hh : C.Solves t h) (s : S) : 0 ≤ h s := by
  obtain ⟨m, _, hm⟩ := Finset.univ.exists_min_image h ⟨t, Finset.mem_univ t⟩
  have ht : m = t := by
    by_contra hn
    have hb := C.mono (f := fun _ => h m) (g := h) (fun r => hm r (Finset.mem_univ r)) m
    rw [C.const] at hb
    linarith [hh.2 m hn]
  rw [ht] at hm
  exact hh.1 ▸ hm s (Finset.mem_univ s)

theorem Solves.upper (hh : C.Solves t h) (n : ℕ) (s : S) : C.trunc t n s ≤ h s := by
  induction n generalizing s with
  | zero => rw [C.trunc_zero]; exact hh.nonneg s
  | succ n ih =>
    rw [C.trunc_succ]
    split
    · exact hh.nonneg s
    · rename_i hs
      exact (add_le_add_right (C.mono ih s) 1).trans_eq (hh.2 s hs).symm

omit [Fintype S] in
/-- A direct finite-horizon lower bound. No separate recurrence or
integrability assumption is required. -/
theorem Solves.lower (hh : C.Solves t h) {B : ℝ} (hb : ∀ s, h s ≤ B)
    (n : ℕ) (s : S) : n * h s ≤ (n + B) * C.trunc t n s := by
  induction n generalizing s with
  | zero => simp [trunc_zero]
  | succ n ih =>
    rw [C.trunc_succ, Nat.cast_succ]
    split
    · rename_i hs
      simp [hs, hh.1]
    · rename_i hs
      have hu := C.mono (f := fun r => (n : ℝ) * h r)
        (g := fun r => (n + B) * C.trunc t n r) ih s
      rw [C.scale, C.scale] at hu
      have hp := C.trunc_nonneg t (n + 1) s
      rw [C.trunc_succ, ite_eq_right hs] at hp
      linarith only [hu, hp, hb s, congrArg (fun r => (n : ℝ) * r) (hh.2 s hs)]

theorem Solves.isLUB (hh : C.Solves t h) (s : S) :
    IsLUB (Set.range fun n => C.trunc t n s) (h s) := by
  obtain ⟨m, _, hm⟩ := Finset.univ.exists_max_image h ⟨s, Finset.mem_univ s⟩
  constructor
  · rintro _ ⟨n, rfl⟩
    exact hh.upper n s
  · intro b hbound
    by_contra! hn
    obtain ⟨n, hlt⟩ := exists_nat_gt (h m * b / (h s - b))
    have h₁ := (div_lt_iff₀ (sub_pos.mpr hn)).mp hlt
    have h₂ := hh.lower (B := h m) (fun r => hm r (Finset.mem_univ r)) n s
    have h₃ := mul_le_mul_of_nonneg_left
      (show C.trunc t n s ≤ b from hbound ⟨n, rfl⟩)
      (add_nonneg (Nat.cast_nonneg n) (hh.nonneg m))
    linarith only [h₁, h₂, h₃]

theorem Solves.meanHit_eq (hh : C.Solves t h) (s : S) : C.meanHit t s = h s :=
  (hh.isLUB s).sSup_eq

theorem Solves.unique (hh : C.Solves t h) {g : S → ℝ} (hg : C.Solves t g) : h = g :=
  funext fun s => (hh.isLUB s).unique (hg.isLUB s)

/-- The first-passage probabilities sum to one whenever a finite solution
exists. We express nonnegative sums by their partial-sum least upper bounds. -/
theorem Solves.total_mass (hh : C.Solves t h) (s : S) :
    IsLUB (Set.range fun n : ℕ => ∑ k ∈ Finset.range (n + 1), C.first t k s) 1 := by
  constructor
  · rintro _ ⟨n, rfl⟩
    exact (le_add_of_nonneg_right (C.survival_nonneg t n s)).trans_eq (C.mass_survival t n s)
  · intro b hb
    by_contra! hn
    obtain ⟨n, hn'⟩ := exists_nat_gt (h s / (1 - b))
    have hlt := (div_lt_iff₀ (sub_pos.mpr hn)).mp hn'
    have ha : 1 - b ≤ C.survival t n s := by
      have hc : (∑ k ∈ Finset.range (n + 1), C.first t k s) ≤ b := hb ⟨n, rfl⟩
      linarith only [C.mass_survival t n s, hc]
    have hu : (n : ℝ) * (1 - b) ≤ C.trunc t n s := by
      have hv : (∑ _ ∈ Finset.range n, (1 - b)) ≤ C.trunc t n s :=
        Finset.sum_le_sum fun k hk =>
          ha.trans (C.survival_decreasing t s (Finset.mem_range.mp hk).le)
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hv
    exact (not_lt_of_ge (hu.trans (hh.upper n s))) hlt

/-- The same value is the expectation computed directly from the masses.
The second block of n survival terms bounds n times the tail at 2n. -/
theorem Solves.expectation (hh : C.Solves t h) (s : S) :
    IsLUB (Set.range fun n : ℕ =>
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) * C.first t k s) (h s) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    have hp := mul_nonneg (Nat.cast_nonneg n) (C.survival_nonneg t n s)
    linarith only [C.moment_survival t n s, hh.upper n s, hp]
  · intro b hb
    have havg : h s ≤ (h s + b) / 2 := by
      apply (hh.isLUB s).2
      rintro _ ⟨n, rfl⟩
      have hblock : (n : ℝ) * C.survival t (n + n) s ≤
          C.trunc t (n + n) s - C.trunc t n s := by
        unfold trunc
        rw [Finset.sum_range_add, add_sub_cancel_left]
        have hu : (∑ _ ∈ Finset.range n, C.survival t (n + n) s) ≤
            ∑ k ∈ Finset.range n, C.survival t (n + k) s :=
          Finset.sum_le_sum fun k hk => C.survival_decreasing t s
            (Nat.add_le_add_left (Finset.mem_range.mp hk).le n)
        simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hu
      have he := C.moment_survival t (n + n) s
      rw [Nat.cast_add] at he
      have hc : (∑ k ∈ Finset.range (n + n + 1), (k : ℝ) * C.first t k s) ≤ b :=
        hb ⟨n + n, rfl⟩
      linarith only [hc, he, hblock, hh.upper (n + n) s]
    linarith only [havg]

end Chain

variable {D : Type*} [Fintype D]

def act (A : D → D → ℝ) (f : D → ℝ) (i : D) : ℝ := ∑ k, A i k * f k

/-- The base matrix P is doubly stochastic. A segment i has x i individual states. -/
structure Expansion (D : Type*) [Fintype D] where
  P : D → D → ℝ
  x : D → ℕ
  pos (i : D) : 0 < x i
  nonneg (i k : D) : 0 ≤ P i k
  row (i : D) : ∑ k, P i k = 1
  col (k : D) : ∑ i, P i k = 1

namespace Expansion

variable (E : Expansion D)

def total : ℝ := ∑ i, (E.x i : ℝ)

abbrev State := Σ i, Fin (E.x i)

def start (i : D) : E.State := ⟨i, 0, E.pos i⟩

theorem total_pos (i : D) : 0 < E.total :=
  Finset.sum_pos (fun j _ => Nat.cast_pos.mpr (E.pos j)) ⟨i, Finset.mem_univ i⟩

theorem total_eq_card : E.total = Fintype.card E.State := by
  simp [total, Fintype.card_sigma]

theorem act_const (a : ℝ) (i : D) : act E.P (fun _ => a) i = a := by
  rw [act, ← Finset.sum_mul, E.row, one_mul]

theorem sum_act (f : D → ℝ) : ∑ i, act E.P f i = ∑ k, f k := by
  unfold act
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, E.col, one_mul]

/-- At the end of a segment jump to a new segment start using P.
At all other positions move forward one step with probability one. -/
def forward (f : E.State → ℝ) (s : E.State) : ℝ :=
  if h : s.2.val + 1 < E.x s.1 then f ⟨s.1, s.2.val + 1, h⟩
  else act E.P (fun i => f (E.start i)) s.1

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

/-- Telescoping through a segment leaves precisely its input and output. -/
theorem segment_sum (f : E.State → ℝ) (i : D) :
    (∑ b : Fin (E.x i), (E.chain.step f ⟨i, b⟩ - f ⟨i, b⟩)) =
      act E.P (fun k => f (E.start k)) i - f (E.start i) := by
  let g : ℕ → ℝ := fun n => if h : n < E.x i then f ⟨i, n, h⟩
    else act E.P (fun k => f (E.start k)) i
  calc
    _ = ∑ b : Fin (E.x i), (g (b.val + 1) - g b.val) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hg : g b.val = f ⟨i, b⟩ := by simp [g, b.isLt]
      rw [hg]
      rfl
    _ = g (E.x i) - g 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun n => g (n + 1) - g n), Finset.sum_range_sub]
    _ = _ := by simp [g, E.pos, start]

/-- Counting measure, hence uniform probability, is stationary. -/
theorem stationary (f : E.State → ℝ) :
    ∑ s, E.chain.step f s = ∑ s, f s := by
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib, Fintype.sum_sigma]
  simp_rw [E.segment_sum, Finset.sum_sub_distrib, E.sum_act, sub_self]

/-- Action of a right inverse of I − P + J/q. -/
def Fundamental (F : D → D → ℝ) : Prop :=
  ∀ v i, act F v i - act E.P (act F v) i +
    (∑ k, act F v k) / (Fintype.card D : ℝ) = v i

def Poisson (F : D → D → ℝ) : Prop :=
  ∀ v, ∑ i, v i = 0 → ∀ i, act F v i - act E.P (act F v) i = v i

variable {E} {F : D → D → ℝ}

theorem Fundamental.poisson (h : E.Fundamental F) : E.Poisson F := by
  intro v hv i
  let a := (∑ k, act F v k) / (Fintype.card D : ℝ)
  have ha : ∑ _ : D, a = 0 := by
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => h v k)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, E.sum_act, sub_self,
      zero_add, hv] at he
    exact he
  rw [Finset.sum_const, nsmul_eq_mul] at ha
  have hp : (0 : ℝ) < (Finset.univ : Finset D).card := by
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_univ i⟩)
  have hz := (mul_eq_zero.mp ha).resolve_left hp.ne'
  simpa only [hz, add_zero] using (show
    act F v i - act E.P (act F v) i + a = v i from h v i)

variable [DecidableEq D] (E F)

/-- Explicit expanded transition matrix. Inside a segment the next
position is deterministic. At the last position it selects a segment start. -/
def transition (s r : E.State) : ℝ :=
  if h : s.2.val + 1 < E.x s.1 then
    if (⟨s.1, s.2.val + 1, h⟩ : E.State) = r then 1 else 0
  else if r.2.val = 0 then E.P s.1 r.1 else 0

theorem transition_nonneg (s r : E.State) : 0 ≤ E.transition s r := by
  unfold transition
  split <;> split <;> first | exact E.nonneg _ _ | exact le_rfl | exact zero_le_one

theorem transition_step (f : E.State → ℝ) (s : E.State) :
    act E.transition f s = E.chain.step f s := by
  change act E.transition f s = E.forward f s
  unfold act transition forward
  by_cases hs : s.2.val + 1 < E.x s.1
  · simp [hs, ite_mul]
  simp only [dite_eq_right hs]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_eq_single (⟨0, E.pos k⟩ : Fin (E.x k))]
  · simp [start]
  · intro b hb
    have hn : b.val ≠ 0 := fun e => hb (Fin.ext e)
    simp [hn]

theorem transition_row (s : E.State) : ∑ r, E.transition s r = 1 := by
  have he := E.transition_step (fun _ => 1) s
  simpa only [act, mul_one, E.chain.const] using he

theorem transition_col (r : E.State) : ∑ s, E.transition s r = 1 := by
  have he := E.stationary (fun t => if r = t then 1 else 0)
  simp_rw [← E.transition_step, act, mul_ite, mul_one, mul_zero] at he
  simpa using he

/-- x − T eⱼ has sum zero. -/
def charge (j i : D) : ℝ := (E.x i : ℝ) - if i = j then E.total else 0

theorem charge_sum (j : D) : ∑ i, E.charge j i = 0 := by
  simp [charge, Finset.sum_sub_distrib, total]

def headHit (j i : D) : ℝ := act F (E.charge j) i - act F (E.charge j) j

theorem headHit_self (j : D) : E.headHit F j j = 0 := sub_self _

variable {E F}

theorem Poisson.head_diff (h : E.Poisson F) (j i : D) :
    E.headHit F j i - act E.P (E.headHit F j) i = E.charge j i := by
  have ha : act E.P (E.headHit F j) i =
      act E.P (act F (E.charge j)) i - act F (E.charge j) j := by
    simp only [act, headHit, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, E.row, one_mul]
  rw [ha, headHit, sub_sub_sub_cancel_right]
  exact h _ (E.charge_sum j) i

theorem Poisson.head_step (h : E.Poisson F) {j i : D} (hne : i ≠ j) :
    E.headHit F j i = (E.x i : ℝ) + act E.P (E.headHit F j) i := by
  have he := h.head_diff j i
  rw [charge, ite_eq_right hne, sub_zero] at he
  exact sub_eq_iff_eq_add.mp he

variable (E F)

/-- From position b in segment i, the correction T applies exactly when
the target in the same segment lies strictly behind b. -/
def value (t s : E.State) : ℝ :=
  E.headHit F t.1 s.1 + t.2.val - s.2.val +
    if s.1 = t.1 ∧ t.2.val < s.2.val then E.total else 0

theorem value_start (t : E.State) (i : D) :
    E.value F t (E.start i) = E.headHit F t.1 i + t.2.val := by
  simp [value, start]

theorem value_self (t : E.State) : E.value F t t = 0 := by
  simp [value, headHit_self]

theorem value_move {i j : D} {a : Fin (E.x j)} {b : Fin (E.x i)}
    (hne : (⟨i, b⟩ : E.State) ≠ ⟨j, a⟩) (h : b.val + 1 < E.x i) :
    E.value F ⟨j, a⟩ ⟨i, b⟩ = 1 + E.value F ⟨j, a⟩ ⟨i, b.val + 1, h⟩ := by
  have hc : (i = j ∧ a.val < b.val + 1) ↔ (i = j ∧ a.val < b.val) := by
    constructor
    · rintro ⟨rfl, hab⟩
      have hd : b.val ≠ a.val := fun e => hne (by rw [Fin.ext e])
      exact ⟨rfl, by omega⟩
    · rintro ⟨e, hab⟩
      exact ⟨e, by omega⟩
  simp only [value, hc, Nat.cast_succ]
  ring

theorem jump_value (t : E.State) (i : D) :
    act E.P (fun k => E.value F t (E.start k)) i =
      act E.P (E.headHit F t.1) i + t.2.val := by
  simp only [value_start, act, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, E.row, one_mul]

variable {E F}

theorem Poisson.value_jump (h : E.Poisson F) {i j : D} {a : Fin (E.x j)}
    {b : Fin (E.x i)} (hne : (⟨i, b⟩ : E.State) ≠ ⟨j, a⟩)
    (hlast : ¬ b.val + 1 < E.x i) :
    E.value F ⟨j, a⟩ ⟨i, b⟩ = 1 + act E.P (fun k => E.value F ⟨j, a⟩ (E.start k)) i := by
  have hb : (E.x i : ℝ) = b.val + 1 := by exact_mod_cast (show E.x i = b.val + 1 by omega)
  have hc : (i = j ∧ a.val < b.val) ↔ i = j := by
    refine ⟨And.left, ?_⟩
    rintro rfl
    have hd : b.val ≠ a.val := fun e => hne (by rw [Fin.ext e])
    exact ⟨rfl, by omega⟩
  rw [E.jump_value]
  simp only [value, hc]
  have he := h.head_diff j i
  rw [charge, hb] at he
  linarith only [he]

/-- The explicit candidate solves the first-step equations at every
expanded state, including segment ends and lengths equal to one. -/
theorem Poisson.solves (h : E.Poisson F) (t : E.State) :
    E.chain.Solves t (E.value F t) := by
  refine ⟨E.value_self F t, ?_⟩
  obtain ⟨j, a⟩ := t
  rintro ⟨i, b⟩ hne
  change _ = 1 + E.forward _ _
  unfold forward
  split
  · exact E.value_move F hne ‹_›
  · exact h.value_jump hne ‹_›

theorem Poisson.hit (h : E.Poisson F) (t s : E.State) :
    E.chain.meanHit t s = E.value F t s := (h.solves t).meanHit_eq s

theorem Poisson.hit_start (h : E.Poisson F) (i j : D) (a : Fin (E.x j)) :
    E.chain.meanHit ⟨j, a⟩ (E.start i) = E.headHit F j i + a.val := by
  rw [h.hit, value_start]

/-- The real-valued hitting formula has a normalized first-passage law.
Nonnegative partial sums of its first moment have precisely this supremum. -/
theorem Poisson.first_law (h : E.Poisson F) (t s : E.State) :
    (∀ n, 0 ≤ E.chain.first t n s) ∧
    IsLUB (Set.range fun n : ℕ =>
      ∑ k ∈ Finset.range (n + 1), E.chain.first t k s) 1 ∧
    IsLUB (Set.range fun n : ℕ =>
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) * E.chain.first t k s) (E.chain.meanHit t s) := by
  rw [h.hit]
  exact ⟨fun n => E.chain.first_nonneg t n s, (h.solves t).total_mass s,
    (h.solves t).expectation s⟩

/-- The matrix equation characterizes the same first-passage expectation. -/
theorem Poisson.matrix_iff (h : E.Poisson F) (t : E.State) (g : E.State → ℝ) :
    (g t = 0 ∧ ∀ s, s ≠ t → g s = 1 + ∑ r, E.transition s r * g r) ↔
      g = E.chain.meanHit t := by
  have he : E.chain.meanHit t = E.value F t := funext (h.hit t)
  change (g t = 0 ∧ ∀ s, s ≠ t → g s = 1 + act E.transition g s) ↔ _
  simp_rw [E.transition_step, he]
  exact ⟨fun hg => Chain.Solves.unique hg (h.solves t), fun hg => hg.symm ▸ h.solves t⟩

/-- Positive entries of the expanded transition matrix connect every
ordered pair. Periodicity is unrestricted. -/
theorem Poisson.irreducible (h : E.Poisson F) (s t : E.State) :
    Relation.ReflTransGen (fun i j => 0 < E.transition i j) s t := by
  by_contra hn
  have hz (n : ℕ) : E.chain.first t n s = 0 := by
    induction n generalizing s with
    | zero =>
      have he : s ≠ t := fun e => hn (e ▸ Relation.ReflTransGen.refl)
      rw [Chain.first, ite_eq_right he]
    | succ n ih =>
      rw [Chain.first]
      split
      · rfl
      rw [← E.transition_step]
      refine Finset.sum_eq_zero fun r _ => ?_
      rcases (E.transition_nonneg s r).eq_or_lt with he | hp
      · rw [← he, zero_mul]
      · rw [ih r (fun hr => hn (.head hp hr)), mul_zero]
  have hu : (1 : ℝ) ≤ 0 := by
    apply (h.first_law t s).2.1.2
    rintro _ ⟨n, rfl⟩
    simp [hz]
  exact one_pos.not_ge hu

/-- The compressed equations with the single absorbing boundary j also
determine their solution uniquely. The column sums fill in the missing
harmonic equation for the difference of two such solutions. -/
theorem Poisson.head_unique (h : E.Poisson F) {j : D} {g : D → ℝ}
    (hg : g j = 0)
    (hstep : ∀ i, i ≠ j → g i = (E.x i : ℝ) + act E.P g i) :
    g = E.headHit F j := by
  let d : D → ℝ := fun i => g i - E.headHit F j i
  have hd : ∀ i, i ≠ j → d i - act E.P d i = 0 := by
    intro i hi
    have he : act E.P d i = act E.P g i - act E.P (E.headHit F j) i := by
      simp only [d, act, mul_sub, Finset.sum_sub_distrib]
    rw [he]
    unfold d
    linarith only [hstep i hi, h.head_step hi]
  have hdj : d j - act E.P d j = 0 := by
    rw [← Fintype.sum_eq_single (f := fun i => d i - act E.P d i) j hd,
      Finset.sum_sub_distrib, sum_act, sub_self]
  have harm (s : E.State) : E.chain.step (fun r => d r.1) s = d s.1 := by
    change E.forward (fun r => d r.1) s = d s.1
    unfold forward
    split
    · rfl
    · change act E.P d s.1 = d s.1
      by_cases he : s.1 = j
      · rw [he, sub_eq_zero.mp hdj]
      · exact (sub_eq_zero.mp (hd s.1 he)).symm
  let t := E.start j
  have hs := h.solves t
  have hs' : E.chain.Solves t (fun s => E.value F t s + d s.1) := by
    constructor
    · dsimp only
      rw [hs.1]
      change 0 + (g j - E.headHit F j j) = 0
      rw [hg, E.headHit_self, sub_zero, zero_add]
    · intro s hne
      dsimp only
      rw [E.chain.add (E.value F t) (fun r => d r.1), harm, hs.2 s hne, add_assoc]
  funext i
  have he := congrFun (hs'.unique hs) (E.start i)
  exact sub_eq_zero.mp (add_left_cancel (he.trans (add_zero _).symm))

variable (E F)

theorem act_charge (j i : D) :
    act F (E.charge j) i = (∑ k, F i k * E.x k) - F i j * E.total := by
  simp [act, charge, mul_sub, Finset.sum_sub_distrib, mul_ite]

/-- The dependence on the initial segment cancels in the weighted sum. -/
theorem head_sum (i : D) :
    (∑ j, (E.x j : ℝ) * E.headHit F j i) =
    E.total * (∑ j, F j j * E.x j) - ∑ j, ∑ k, (E.x j : ℝ) * F j k * E.x k := by
  have hterm (j : D) : (E.x j : ℝ) * E.headHit F j i =
      ((E.x j : ℝ) * (∑ k, F i k * E.x k) - E.total * (F i j * E.x j)) +
      (E.total * (F j j * E.x j) - ∑ k, (E.x j : ℝ) * F j k * E.x k) := by
    rw [headHit, act_charge, act_charge]
    have he : ∑ k, (E.x j : ℝ) * F j k * E.x k =
        (E.x j : ℝ) * ∑ k, F j k * E.x k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    rw [he]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  simp [total]

private theorem offset_sum (n : ℕ) :
    (∑ a : Fin n, (a.val : ℝ)) = ((n : ℝ) ^ 2 - n) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ))]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem behind_sum (w : ℝ) {n b : ℕ} (hb : b ≤ n) :
    (∑ a : Fin n, if a.val < b then w else 0) = b * w := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < b then w else 0)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [Finset.sum_range_add]
  have hu : (∑ k ∈ Finset.range b, if k < b then w else 0) =
      ∑ _ ∈ Finset.range b, w :=
    Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)
  have hv : (∑ k ∈ Finset.range m, if b + k < b then w else 0) = 0 :=
    Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)
  rw [hu, hv, Finset.sum_const, nsmul_eq_mul, Finset.card_range, add_zero]

theorem target_segment (s : E.State) (j : D) :
    (∑ a : Fin (E.x j), E.value F ⟨j, a⟩ s) =
      (E.x j : ℝ) * E.headHit F j s.1 + (((E.x j : ℝ) ^ 2 - E.x j) / 2) -
        E.x j * (s.2.val : ℝ) + if s.1 = j then (s.2.val : ℝ) * E.total else 0 := by
  have he : (∑ a : Fin (E.x j), if s.1 = j ∧ a.val < s.2.val then E.total else 0) =
      if s.1 = j then (s.2.val : ℝ) * E.total else 0 := by
    by_cases h : s.1 = j
    · subst j
      simpa using behind_sum E.total s.2.isLt.le
    · simp [h]
  simp only [value, Finset.sum_add_distrib, Finset.sum_sub_distrib, he, offset_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Uniform target average, with the initial state left arbitrary. -/
def kemeny (s : E.State) : ℝ := (∑ t, E.chain.meanHit t s) / E.total

def quadratic (F : D → D → ℝ) : ℝ :=
  E.total * (∑ j, F j j * E.x j) - (∑ i, ∑ j, (E.x i : ℝ) * F i j * E.x j) +
    (1 / 2) * ∑ j, (E.x j : ℝ) ^ 2

theorem value_sum (s : E.State) :
    (∑ t, E.value F t s) = E.quadratic F - E.total / 2 := by
  rw [Fintype.sum_sigma]
  simp_rw [E.target_segment]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    E.head_sum, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Fintype.sum_ite_eq]
  unfold quadratic total
  ring

variable {E F}

/-- Exact quadratic identity for the expected hitting time of a uniformly
random target, including when the starting position is inside a segment. -/
theorem Poisson.kemeny_formula (h : E.Poisson F) (s : E.State) :
    E.total * (E.kemeny s + 1 / 2) = E.quadratic F := by
  unfold kemeny
  simp_rw [h.hit]
  rw [E.value_sum, mul_add, mul_div_cancel₀ _ (E.total_pos s.1).ne']
  ring

theorem Poisson.independent (h : E.Poisson F) (s r : E.State) :
    E.kemeny s = E.kemeny r := by
  unfold kemeny
  simp_rw [h.hit, E.value_sum]

theorem Fundamental.kemeny_formula (h : E.Fundamental F) (s : E.State) :
    E.total * (E.kemeny s + 1 / 2) =
      E.total * (∑ j, F j j * E.x j) - (∑ i, ∑ j, (E.x i : ℝ) * F i j * E.x j) +
        (1 / 2) * ∑ j, (E.x j : ℝ) ^ 2 :=
  h.poisson.kemeny_formula s


end Expansion
end Kemeny.FirstHit
end FirstHitSource

noncomputable section KernelSource
/-!
# The fundamental matrix of a nonbacktracking dart kernel

Connectedness uses ordinary edges between incident vertices. Loops and
parallel edges are allowed. The energy identity forces harmonic functions
to be constant. A finite elimination argument supplies the right inverse.
-/


namespace Kemeny

open FirstHit

namespace FirstHit

variable {D : Type*} [DecidableEq D]

private def LinearOp (A : (D → ℝ) → D → ℝ) : Prop :=
  ∀ (u v : D → ℝ) (a : ℝ) (i : D), A (fun k => u k + a * v k) i = A u i + a * A v i

omit [DecidableEq D] in
private theorem LinearOp.zero {A : (D → ℝ) → D → ℝ} (ha : LinearOp A) (i : D) :
    A (fun _ => 0) i = 0 := by
  have he := ha (fun _ => 0) (fun _ => 0) 1 i
  simp only [mul_zero, add_zero, one_mul] at he
  linarith

/-- Eliminate a pivot row and column while retaining the original ambient
index type. The active row and column sets need only have the same size. -/
private theorem eliminate (n : ℕ) (S T : Finset D)
    (hs : S.card = n) (ht : T.card = n)
    (A : (D → ℝ) → D → ℝ) (ha : LinearOp A)
    (hinj : ∀ u : D → ℝ, (∀ k, k ∉ T → u k = 0) →
      (∀ k ∈ S, A u k = 0) → ∀ k, u k = 0)
    (v : D → ℝ) : ∃ u : D → ℝ, (∀ k, k ∉ T → u k = 0) ∧ ∀ k ∈ S, A u k = v k := by
  induction n generalizing S T A v with
  | zero =>
    refine ⟨fun _ => 0, fun _ _ => rfl, ?_⟩
    simp [Finset.card_eq_zero.mp hs]
  | succ n ih =>
    have ht' : 0 < T.card := ht ▸ Nat.succ_pos n
    obtain ⟨j, hj⟩ := Finset.card_pos.mp ht'
    let e : D → ℝ := fun k => if k = j then 1 else 0
    have ej : e j = 1 := by simp [e]
    have es (k : D) (hk : k ∉ T) : e k = 0 := ite_eq_right (by rintro rfl; contradiction)
    have hp : ∃ i ∈ S, A e i ≠ 0 := by
      by_contra! hn
      exact one_ne_zero (ej.symm.trans (hinj e es hn j))
    obtain ⟨i, hi, hpi⟩ := hp
    let B : (D → ℝ) → D → ℝ := fun u k => A u k - A u i / A e i * A e k
    have hb : LinearOp B := by
      intro u w a k
      unfold B
      rw [ha, ha u w a i]
      ring
    have hb0 : ∀ u : D → ℝ, (∀ k, k ∉ T.erase j → u k = 0) →
        (∀ k ∈ S.erase i, B u k = 0) → ∀ k, u k = 0 := by
      intro u hu hz k
      let w : D → ℝ := fun r => u r + (-(A u i / A e i)) * e r
      have hw (r : D) (hr : r ∉ T) : w r = 0 := by
        have he : r ∉ T.erase j := fun h => hr (Finset.mem_of_mem_erase h)
        simp [w, es r hr, hu r he]
      have hw0 (r : D) (hr : r ∈ S) : A w r = 0 := by
        unfold w
        rw [ha, neg_mul, ← sub_eq_add_neg]
        by_cases he : r = i
        · rw [he, div_mul_cancel₀ _ hpi, sub_self]
        · exact hz r (Finset.mem_erase.mpr ⟨he, hr⟩)
      by_cases he : k = j
      · exact hu k (by simp [he])
      · simpa [w, e, he] using hinj w hw hw0 k
    let y : D → ℝ := fun k => v k - v i / A e i * A e k
    obtain ⟨u, hu, hu0⟩ := ih (S.erase i) (T.erase j)
      (by rw [Finset.card_erase_of_mem hi, hs]; rfl)
      (by rw [Finset.card_erase_of_mem hj, ht]; rfl) B hb hb0 y
    refine ⟨fun r => u r + ((v i - A u i) / A e i) * e r, ?_, ?_⟩
    · intro k hk
      have he : k ∉ T.erase j := fun h => hk (Finset.mem_of_mem_erase h)
      simp [es k hk, hu k he]
    · intro k hk
      rw [ha]
      by_cases he : k = i
      · rw [he, div_mul_cancel₀ _ hpi]
        ring
      · have hu' := hu0 k (Finset.mem_erase.mpr ⟨he, hk⟩)
        unfold B y at hu'
        rw [sub_div, sub_mul]
        linarith only [hu']

omit [DecidableEq D] in
private theorem LinearOp.sum {A : (D → ℝ) → D → ℝ} (ha : LinearOp A)
    (u : D → D → ℝ) (a : D → ℝ) (S : Finset D) (i : D) :
    A (fun k => ∑ j ∈ S, u j k * a j) i = ∑ j ∈ S, A (u j) i * a j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ha.zero]
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    have he : (fun k => u j k * a j + ∑ l ∈ S, u l k * a l) =
        fun k => (∑ l ∈ S, u l k * a l) + a j * u j k := by
      funext k
      rw [add_comm, mul_comm (a j)]
    rw [he, ha, ih]
    ring

variable [Fintype D]

private theorem inverse_exists (A : (D → ℝ) → D → ℝ) (ha : LinearOp A)
    (hinj : ∀ u : D → ℝ, (∀ k, A u k = 0) → ∀ k, u k = 0) :
    ∃ F : D → D → ℝ, ∀ v i, A (act F v) i = v i := by
  have cols (j : D) : ∃ u : D → ℝ, ∀ i, A u i = if i = j then 1 else 0 := by
    obtain ⟨u, _, hu⟩ := eliminate (Fintype.card D) Finset.univ Finset.univ
      Finset.card_univ Finset.card_univ A ha
      (fun u _ h => hinj u (fun k => h k (Finset.mem_univ _)))
      (fun i => if i = j then 1 else 0)
    exact ⟨u, fun i => hu i (Finset.mem_univ _)⟩
  choose u hu using cols
  refine ⟨fun i j => u j i, ?_⟩
  intro v i
  change A (fun k => ∑ j, u j k * v j) i = v i
  rw [ha.sum]
  simp [hu, ite_mul]

namespace Expansion

variable (E : Expansion D)

/-- Centered operator whose inverse is the fundamental matrix. -/
def centered (u : D → ℝ) (i : D) : ℝ :=
  u i - act E.P u i + (∑ j, u j) / (Fintype.card D : ℝ)

omit [DecidableEq D] in
private theorem centered_linear : LinearOp E.centered := by
  intro u v a i
  have hact : act E.P (fun k => u k + a * v k) i = act E.P u i + a * act E.P v i := by
    simp only [act, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  unfold centered
  rw [hact, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

omit [DecidableEq D] in
private theorem centered_kernel
    (hc : ∀ u : D → ℝ, (∀ i, act E.P u i = u i) → ∀ i j, u i = u j)
    (u : D → ℝ) (hu : ∀ k, E.centered u k = 0) (i : D) : u i = 0 := by
  have hq : (Fintype.card D : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩) : (0 : ℝ) < _).ne'
  have hs : ∑ j, u j = 0 := by
    have he := Finset.sum_eq_zero (s := Finset.univ) (fun k _ => hu k)
    unfold centered at he
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, E.sum_act, sub_self, zero_add,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_div_cancel₀ _ hq] at he
    exact he
  have hh (k : D) : act E.P u k = u k := by
    have he := hu k
    rw [centered, hs, zero_div, add_zero] at he
    exact (sub_eq_zero.mp he).symm
  have he : ∑ _ : D, u i = 0 := (Finset.sum_congr rfl (fun k _ => hc u hh i k)).trans hs
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at he
  exact (mul_eq_zero.mp he).resolve_left hq

/-- Constancy of harmonic functions suffices for the fundamental matrix,
without aperiodicity or a convergence assumption on powers of P. -/
theorem fundamental_of_harmonic
    (hc : ∀ u : D → ℝ, (∀ i, act E.P u i = u i) → ∀ i j, u i = u j) :
    ∃ F, E.Fundamental F :=
  inverse_exists E.centered E.centered_linear (E.centered_kernel hc)

omit [DecidableEq D] in
theorem centered_injective
    (hc : ∀ u : D → ℝ, (∀ i, act E.P u i = u i) → ∀ i j, u i = u j) :
    Function.Injective E.centered := by
  intro u v huv
  have he (k : D) : E.centered (fun r => u r + (-1) * v r) k = 0 := by
    rw [E.centered_linear, huv]
    ring
  funext i
  linarith only [E.centered_kernel hc _ he i]

theorem fundamental_unique
    (hc : ∀ u : D → ℝ, (∀ i, act E.P u i = u i) → ∀ i j, u i = u j)
    {F B : D → D → ℝ} (hf : E.Fundamental F) (hb : E.Fundamental B) : F = B := by
  funext i j
  let v : D → ℝ := fun k => if k = j then 1 else 0
  have he : act F v = act B v :=
    E.centered_injective hc (funext fun k => (hf v k).trans (hb v k).symm)
  simpa [act, v, mul_ite] using congrFun he i

end Expansion
end FirstHit

namespace DartGraph

variable {D V : Type*} [Fintype D] [DecidableEq D] [DecidableEq V] (G : DartGraph D V)

/-- Ordinary connectivity on incident vertices. Both directions of an edge
are available, and there is no nonbacktracking constraint on these paths. -/
def Connected : Prop :=
  ∀ i j, Relation.ReflTransGen
    (fun v w => ∃ k, G.tail k = v ∧ G.tail (G.rev k) = w) (G.tail i) (G.tail j)

/-- Transition probabilities of the nonbacktracking walk on darts. -/
def kernel (i j : D) : ℝ :=
  if j ∈ (G.outgoing (G.tail (G.rev i))).erase (G.rev i) then
    1 / ((G.degree (G.tail (G.rev i)) : ℝ) - 1)
  else 0

theorem kernel_nonneg (hd : G.MinThree) (i j : D) : 0 ≤ G.kernel i j := by
  unfold kernel
  split
  · exact div_nonneg zero_le_one (by linarith [G.degree_ge hd (G.rev i)])
  · exact le_rfl

theorem kernel_act (u : D → ℝ) (i : D) :
    act G.kernel u i = G.transition u i := by
  let S := (G.outgoing (G.tail (G.rev i))).erase (G.rev i)
  let d := (G.degree (G.tail (G.rev i)) : ℝ) - 1
  have hs : Finset.univ.filter (fun j => j ∈ S) = S := by ext; simp
  change (∑ j, (if j ∈ S then 1 / d else 0) * u j) = (∑ j ∈ S, u j) / d
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter, hs, ← Finset.mul_sum]
  ring

theorem kernel_row (hd : G.MinThree) (i : D) : ∑ j, G.kernel i j = 1 := by
  have hj : G.rev i ∈ G.outgoing (G.tail (G.rev i)) := by simp [outgoing]
  have hpos : 1 ≤ (G.outgoing (G.tail (G.rev i))).card :=
    Finset.card_pos.mpr ⟨_, hj⟩
  have hd1 : (G.degree (G.tail (G.rev i)) : ℝ) - 1 ≠ 0 := by
    linarith [G.degree_ge hd (G.rev i)]
  have he := G.kernel_act (fun _ => 1) i
  simp only [act, mul_one] at he
  rw [he, transition, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem hj, Nat.cast_sub hpos, Nat.cast_one]
  exact div_self hd1

theorem sum_transition (hd : G.MinThree) (u : D → ℝ) :
    ∑ i, G.transition u i = ∑ i, u i := by
  have hz : ∑ i, G.jump u i = 0 := by
    simpa using G.sum_tail_mul (G.sum_jump u) (fun _ => 1)
  rw [← Equiv.sum_comp G.rev (G.transition u)]
  simp_rw [G.transition_rev hd, Finset.sum_sub_distrib, hz, sub_zero]

theorem kernel_col (hd : G.MinThree) (j : D) : ∑ i, G.kernel i j = 1 := by
  have he := G.sum_transition hd (fun k => if k = j then 1 else 0)
  simp_rw [← G.kernel_act, act, mul_ite, mul_one, mul_zero] at he
  simpa using he

/-- Replace every dart by a deterministic segment and apply the original
nonbacktracking probabilities at its last position. -/
def expansion (hd : G.MinThree) (x : D → ℕ) (hx : ∀ i, 0 < x i) : Expansion D where
  P := G.kernel
  x := x
  pos := hx
  nonneg := G.kernel_nonneg hd
  row := G.kernel_row hd
  col := G.kernel_col hd

/-- Equality in the norm loss forces every harmonic observable to be
constant on each tail fiber and invariant under reversal. -/
theorem harmonic_fiber (hd : G.MinThree) (u : D → ℝ)
    (hh : ∀ i, G.transition u i = u i) (i : D) :
    u i = G.mean u (G.tail i) ∧ u (G.rev i) = u i := by
  have hzero : ∑ j, G.weight j * G.jump u j ^ 2 = 0 := by
    rw [← G.norm_loss hd]
    simp_rw [hh, sub_self]
  have hw (j : D) : 0 < G.weight j := by linarith [G.weight_ge hd j]
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hw j).le (sq_nonneg _))).mp hzero i (Finset.mem_univ i)
  have hc := sq_eq_zero_iff.mp ((mul_eq_zero.mp hj).resolve_left (hw i).ne')
  constructor
  · have hpos : 0 < (G.degree (G.tail i) : ℝ) / ((G.degree (G.tail i) : ℝ) - 1) := by
      have h := G.degree_ge hd i
      exact div_pos (by linarith) (by linarith)
    rw [jump] at hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hpos.ne')
  · rw [← hh (G.rev i), G.transition_rev hd, hc, sub_zero]

theorem harmonic_constant (hd : G.MinThree) (hconn : G.Connected) (u : D → ℝ)
    (hh : ∀ i, G.transition u i = u i) (i j : D) : u i = u j := by
  have hf := G.harmonic_fiber hd u hh
  have step (v w : V) (hvw : ∃ k, G.tail k = v ∧ G.tail (G.rev k) = w) :
      G.mean u v = G.mean u w := by
    obtain ⟨k, rfl, rfl⟩ := hvw
    rw [← (hf k).1, ← (hf (G.rev k)).1, (hf k).2]
  have hs : ∀ v w, Relation.ReflTransGen
      (fun a b => ∃ k, G.tail k = a ∧ G.tail (G.rev k) = b) v w →
      G.mean u v = G.mean u w := by
    intro v w h
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (step _ _ h)
  exact (hf i).1.trans ((hs _ _ (hconn i j)).trans (hf j).1.symm)

theorem fundamental_exists (hd : G.MinThree) (hconn : G.Connected)
    (x : D → ℕ) (hx : ∀ i, 0 < x i) :
    ∃ F, (G.expansion hd x hx).Fundamental F := by
  apply Expansion.fundamental_of_harmonic
  intro u hu
  exact G.harmonic_constant hd hconn u (fun i => (G.kernel_act u i).symm.trans (hu i))

/-- One matrix for all choices of segment lengths. -/
def fundamental (hd : G.MinThree) (hconn : G.Connected) : D → D → ℝ :=
  Classical.choose (G.fundamental_exists hd hconn (fun _ => 1) (fun _ => Nat.one_pos))

theorem isFundamental (hd : G.MinThree) (hconn : G.Connected)
    (x : D → ℕ) (hx : ∀ i, 0 < x i) :
    (G.expansion hd x hx).Fundamental (G.fundamental hd hconn) :=
  Classical.choose_spec (G.fundamental_exists hd hconn (fun _ => 1) (fun _ => Nat.one_pos))

theorem fundamental_unique (hd : G.MinThree) (hconn : G.Connected)
    {x : D → ℕ} {hx : ∀ i, 0 < x i} {F : D → D → ℝ}
    (hf : (G.expansion hd x hx).Fundamental F) : F = G.fundamental hd hconn := by
  apply (G.expansion hd x hx).fundamental_unique _ hf (G.isFundamental hd hconn x hx)
  intro u hu
  exact G.harmonic_constant hd hconn u (fun i => (G.kernel_act u i).symm.trans (hu i))

theorem poisson (hd : G.MinThree) (hconn : G.Connected)
    {z : D → ℝ} (h0 : ∑ i, z i = 0) (i : D) :
    z i = act (G.fundamental hd hconn) z i - G.transition (act (G.fundamental hd hconn) z) i := by
  rw [← G.kernel_act]
  exact ((G.isFundamental hd hconn (fun _ => 1) (fun _ => Nat.one_pos)).poisson z h0 i).symm

theorem kemeny_formula (hd : G.MinThree) (hconn : G.Connected)
    (x : D → ℕ) (hx : ∀ i, 0 < x i) (s : (G.expansion hd x hx).State) :
    let E := G.expansion hd x hx
    E.total * (E.kemeny s + 1 / 2) = E.quadratic (G.fundamental hd hconn) :=
  (G.isFundamental hd hconn x hx).kemeny_formula s


end DartGraph

end Kemeny
end KernelSource

noncomputable section StrandSource
/- Maximal nonbacktracking strands in a finite graph of minimum degree two. -/

namespace Kemeny.Strand
open DartGraph

variable {D V : Type*} [Fintype D] [DecidableEq V] {G : DartGraph D V}

def branch (G : DartGraph D V) (a : D) := 3 ≤ G.degree (G.tail a)

def step (G : DartGraph D V) (a b : D) :=
  G.tail (G.rev a) = G.tail b ∧ G.degree (G.tail b) = 2 ∧ G.rev a ≠ b

theorem two {a b c : D} (ha : G.degree (G.tail a) = 2)
    (hb : G.tail a = G.tail b) (hc : G.tail a = G.tail c)
    (h : a ≠ b) (k : a ≠ c) : b = c := by
  classical
  obtain ⟨x,y,_,e⟩ := Finset.card_eq_two.mp (show (G.outgoing (G.tail a)).card = 2 from ha)
  have pair (i : D) (hi : G.tail a = G.tail i) : i = x ∨ i = y := by
    have hm : i ∈ G.outgoing (G.tail a) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.symm⟩
    simpa [e] using hm
  rcases pair a rfl with hx|hx <;> rcases pair b hb with hy|hy <;>
    rcases pair c hc with hz|hz <;> grind

theorem step.rev {a b : D} (s : step G a b) : step G (G.rev b) (G.rev a) := by
  unfold step
  rw [G.invol b]
  exact ⟨s.1.symm,s.1.symm ▸ s.2.1,s.2.2.symm⟩

theorem step.det {a b c : D} (s : step G a b) (t : step G a c) : b = c :=
  two (s.1.symm ▸ s.2.1) s.1 t.1 s.2.2 t.2.2

theorem step.exists_of_two {a : D} (h : G.degree (G.tail (G.rev a)) = 2) :
    ∃ b, step G a b := by
  classical
  let v := G.tail (G.rev a)
  obtain ⟨x,y,ne,e⟩ := Finset.card_eq_two.mp (show (G.outgoing v).card = 2 from h)
  have hx : G.tail x = v := (Finset.mem_filter.mp
    (show x ∈ G.outgoing v by simp [e])).2
  have hy : G.tail y = v := (Finset.mem_filter.mp
    (show y ∈ G.outgoing v by simp [e])).2
  by_cases hi : G.rev a = x
  · exact ⟨y,hy.symm,by rw [hy]; exact h,hi.symm ▸ ne⟩
  exact ⟨x,hx.symm,by rw [hx]; exact h,hi⟩

inductive Path (G : DartGraph D V) (a : D) : ℕ → D → Prop
  | nil : Path G a 0 a
  | snoc {n b c} : Path G a n b → step G b c → Path G a (n+1) c

namespace Path
variable {a b c e : D} {n m : ℕ}

theorem append (p : Path G a n b) (q : Path G b m c) : Path G a (n+m) c := by
  induction q with
  | nil => exact p
  | snoc _ s ih => exact ih.snoc s

theorem reverse (p : Path G a n b) : Path G (G.rev b) n (G.rev a) := by
  induction p with
  | nil => exact nil
  | @snoc n b c _ s ih =>
    rw [Nat.add_comm]
    exact (nil.snoc s.rev).append ih

theorem unique (ha : branch G a) (he : branch G e)
    (p : Path G a n b) (q : Path G e m b) : a = e ∧ n = m := by
  unfold branch at ha he
  induction p generalizing m with
  | nil =>
    cases q with
    | nil => exact ⟨rfl,rfl⟩
    | snoc _ t => have := t.2.1; omega
  | snoc _ s ih =>
    cases q with
    | nil => have := s.2.1; omega
    | snoc q t =>
      cases G.rev.injective (s.rev.det t.rev)
      exact ⟨(ih q).1,congrArg Nat.succ (ih q).2⟩

theorem finish (hb : branch G (G.rev b)) (hc : branch G (G.rev c))
    (p : Path G a n b) (q : Path G a m c) : b = c ∧ n = m := by
  obtain ⟨h,k⟩ := unique hb hc p.reverse q.reverse
  exact ⟨G.rev.injective h,k⟩

theorem split (p : Path G a n b) (k : ℕ) (h : k ≤ n) :
    ∃ c, Path G a k c ∧ Path G c (n-k) b := by
  induction p with
  | nil => have : k = 0 := by omega
           subst k; exact ⟨_,nil,nil⟩
  | @snoc n b c p s ih =>
    by_cases hl : k ≤ n
    · obtain ⟨u,x,y⟩ := ih hl
      rw [show n+1-k = n-k+1 by omega]
      exact ⟨u,x,y.snoc s⟩
    have : k = n + 1 := by omega
    subst k
    rw [Nat.sub_self]
    exact ⟨_,p.snoc s,nil⟩

theorem at_eq (p : Path G a n b) (q : Path G a n c) : b = c := by
  induction p generalizing c with
  | nil => cases q; rfl
  | snoc _ s ih =>
    cases q with
    | snoc q t => cases ih q; exact s.det t

theorem no_flip (p : Path G a n b) : b ≠ G.rev a := by
  intro h
  subst b
  obtain ⟨u,x,y⟩ := p.split (n/2) (by omega)
  have z := y.reverse
  rw [G.invol] at z
  by_cases h : n - n/2 = n/2
  · rw [h] at z
    exact G.fixedFree u (z.at_eq x)
  rw [show n-n/2 = n/2+1 by omega] at z
  cases z with
  | snoc z s =>
    have k := z.at_eq x
    exact s.2.2 (congrArg G.rev k)

end Path


variable {a b c : D} {n : ℕ}
def MinTwo (G : DartGraph D V) := ∀ v, 2 ≤ G.degree v

theorem prolong (hd : MinTwo G) (ha : branch G a) (p : Path G a n b) :
    ∃ l c, Path G b l c ∧ branch G (G.rev c) := by
  classical
  let S := Finset.univ.filter (fun d => ∃ l, Path G b l d)
  have hin : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,0,Path.nil⟩
  have hx (d : D) : ∃ l, d ∈ S → Path G b l d := by
    by_cases h : d ∈ S
    · obtain ⟨l,k⟩ := (Finset.mem_filter.mp h).2
      exact ⟨l,fun _ => k⟩
    exact ⟨0,fun e => (h e).elim⟩
  choose f hf using hx
  obtain ⟨d,h,dmax⟩ := S.exists_max_image f ⟨_,hin⟩
  refine ⟨_,_,hf d h,?_⟩
  unfold branch
  by_contra he
  obtain ⟨e,s⟩ := step.exists_of_two (G:=G) (a:=d) (by have := hd (G.tail (G.rev d)); omega)
  have q := (hf d h).snoc s
  have t : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,q⟩
  have eq := (Path.unique ha ha (p.append q) (p.append (hf e t))).2
  have := dmax e t
  omega

def reached (G : DartGraph D V) (d : D) := ∃ a n, branch G a ∧ Path G a n d

theorem reached.rev (hd : MinTwo G) (h : reached G b) : reached G (G.rev b) := by
  obtain ⟨a,n,ha,p⟩ := h
  obtain ⟨l,d,q,hq⟩ := prolong hd ha p
  exact ⟨_,l,hq,q.reverse⟩

theorem full (hd : MinTwo G) (hc : G.Connected) (ha : branch G a) (b : D) :
    reached G b := by
  suffices ∀ v, Relation.ReflTransGen
      (fun v w => ∃ k, G.tail k = v ∧ G.tail (G.rev k) = w) (G.tail a) v →
      ∀ c, G.tail c = v → reached G c from this _ (hc a b) b rfl
  intro v hv
  induction hv with
  | refl =>
    intro c h
    exact ⟨c,0,by unfold branch; rw [h]; exact ha,Path.nil⟩
  | tail _ s ih =>
    obtain ⟨d,e,rfl⟩ := s
    intro c k
    by_cases he : G.rev d = c
    · subst c; exact (ih d e).rev hd
    by_cases h : branch G c
    · exact ⟨_,_,h,Path.nil⟩
    obtain ⟨u,n,t,p⟩ := ih d e
    unfold branch at h
    exact ⟨u,n+1,t,p.snoc ⟨k.symm,by have := hd (G.tail c); omega,he⟩⟩

theorem degree_sum [Fintype V] (G : DartGraph D V) :
    ∑ v, G.degree v = Fintype.card D := by
  simp [degree,outgoing,Finset.sum_card_fiberwise_eq_card_filter]

theorem branch_exists [Fintype V] (h : 2 * Fintype.card V < Fintype.card D) :
    ∃ a, branch G a := by
  by_contra! hn
  have t (v : V) : G.degree v ≤ 2 := by
    by_cases he : (G.outgoing v).Nonempty
    · obtain ⟨d,hd⟩ := he
      have := hn d
      unfold branch at this
      rw [(Finset.mem_filter.mp hd).2] at this
      omega
    simp [degree,Finset.not_nonempty_iff_eq_empty.mp he]
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => t v)
  rw [degree_sum,Finset.sum_const,Finset.card_univ,smul_eq_mul] at hu
  omega

end Kemeny.Strand
end StrandSource

noncomputable section CompressSource
/- Compression canonical on branch darts. Unused labels have degree zero. -/

namespace Kemeny.Strand
open DartGraph
variable {D V : Type*} [Fintype D] [DecidableEq V] {G : DartGraph D V}

abbrev Start (G : DartGraph D V) :=
  {a // branch G a}

instance (G : DartGraph D V) : DecidablePred (branch G) :=
  fun a => inferInstanceAs (Decidable (3 ≤ G.degree (G.tail a)))

variable (hd : MinTwo G)
def depth (a : Start G) := (prolong hd a.prop Path.nil).choose
def last (a : Start G) := (prolong hd a.prop Path.nil).choose_spec.choose

theorem ends (a : Start G) :
    Path G a.val (depth hd a) (last hd a) ∧ branch G (G.rev (last hd a)) :=
  (prolong hd a.prop Path.nil).choose_spec.choose_spec

def back (a : Start G) : Start G := ⟨_,(ends hd a).2⟩

theorem backwards (a : Start G) :
    last hd (back hd a) = G.rev a.val ∧ depth hd (back hd a) = depth hd a := by
  apply Path.finish (ends hd (back hd a)).2 _ (ends hd (back hd a)).1 (ends hd a).1.reverse
  rw [G.invol]
  exact a.prop

theorem back_invol : Function.Involutive (back hd) := by
  intro a
  apply Subtype.ext
  change G.rev (last hd (back hd a)) = a.val
  rw [(backwards hd a).1,G.invol]

def core : DartGraph (Start G) V where
  tail a := G.tail a.val
  rev := ⟨back hd,back hd,back_invol hd,back_invol hd⟩
  invol := back_invol hd
  fixedFree a h := by
    have he : G.rev (last hd a) = a.val := congrArg Subtype.val h
    exact (ends hd a).1.no_flip (by rw [← he,G.invol])

abbrev Pos := Σ a : Start G, Fin (depth hd a + 1)

def pos (s : Pos hd) : D :=
  ((ends hd s.1).1.split s.2.val (Nat.le_of_lt_succ s.2.isLt)).choose

theorem segment (s : Pos hd) :
    Path G s.1.val s.2.val (pos hd s) ∧
    Path G (pos hd s) (depth hd s.1 - s.2.val) (last hd s.1) :=
  ((ends hd s.1).1.split s.2.val (Nat.le_of_lt_succ s.2.isLt)).choose_spec

theorem pos_inj : Function.Injective (pos hd) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ he
  have t := (segment hd ⟨a,i⟩).1
  rw [he] at t
  obtain ⟨e,f⟩ := Path.unique a.prop b.prop t (segment hd ⟨b,j⟩).1
  have : a = b := Subtype.ext e
  subst b
  cases Fin.ext (show i.val = j.val from f)
  rfl

theorem pos_surj (hc : G.Connected) (u : Start G) : Function.Surjective (pos hd) := by
  intro b
  obtain ⟨a,n,ha,p⟩ := full hd hc u.prop b
  obtain ⟨l,c,q,hq⟩ := prolong hd ha p
  let x : Start G := ⟨a,ha⟩
  have he := (Path.finish (ends hd x).2 hq (ends hd x).1 (p.append q)).2
  let i : Fin (depth hd x + 1) := ⟨n,by omega⟩
  exact ⟨⟨x,i⟩, (segment hd ⟨x,i⟩).1.at_eq p⟩

def index (hc : G.Connected) (u : Start G) : Pos hd ≃ D :=
  Equiv.ofBijective (pos hd) ⟨pos_inj hd,pos_surj hd hc u⟩

theorem pos_zero (a : Start G) : pos hd ⟨a,0⟩ = a.val :=
  (segment hd ⟨a,0⟩).1.at_eq Path.nil

theorem pos_last (a : Start G) : pos hd ⟨a,Fin.last (depth hd a)⟩ = last hd a :=
  (segment hd ⟨a,Fin.last (depth hd a)⟩).1.at_eq (ends hd a).1

theorem flip (s : Pos hd) :
    pos hd ⟨back hd s.1,⟨depth hd s.1 - s.2.val, by rw [(backwards hd s.1).2]; exact Nat.lt_succ_of_le (Nat.sub_le _ _)⟩⟩ =
    G.rev (pos hd s) := by
  apply Path.at_eq (segment hd _).1
  exact (segment hd s).2.reverse

theorem advance (a : Start G) (i : ℕ) (h : i < depth hd a) :
    step G (pos hd ⟨a,⟨i,Nat.lt_succ_of_lt h⟩⟩) (pos hd ⟨a,⟨i+1,Nat.succ_lt_succ h⟩⟩) := by
  have p : Path G a.val (i+1) (pos hd ⟨a,⟨i+1,by omega⟩⟩) :=
    (segment hd ⟨a,⟨i+1,by omega⟩⟩).1
  cases p with
  | snoc p s => rw [p.at_eq (segment hd ⟨a,⟨i,by omega⟩⟩).1] at s; exact s


theorem degree_core (v : V) :
    (core hd).degree v = if 3 ≤ G.degree v then G.degree v else 0 := by
  split
  next h =>
    apply Finset.card_bij (fun i _ => i.val)
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
    · exact fun _ _ _ _ e => Subtype.ext e
    · intro b hb
      have he := (Finset.mem_filter.mp hb).2
      exact ⟨⟨b,by unfold branch; rwa [he]⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩
  next h =>
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    apply h
    rw [← (Finset.mem_filter.mp hi).2]
    exact i.prop

theorem core_min : (core hd).MinThree := by
  intro a
  have h : 3 ≤ G.degree ((core hd).tail a) := a.prop
  rw [degree_core,ite_eq_left h]
  exact h

theorem core_conn (hc : G.Connected) : (core hd).Connected := by
  intro i j
  let R := Relation.ReflTransGen
    (fun v w => ∃ k : Start G, G.tail k.val = v ∧ G.tail (back hd k).val = w) (G.tail i.val)
  suffices ∀ v, Relation.ReflTransGen
      (fun v w => ∃ k, G.tail k = v ∧ G.tail (G.rev k) = w) (G.tail i.val) v →
      ∀ d, G.tail d = v → ∃ (a : Start G) (n : ℕ), R (G.tail a.val) ∧ Path G a.val n d by
    obtain ⟨a,n,t,p⟩ := this _ (hc i.val j.val) j.val rfl
    rw [(Path.unique a.prop j.prop p Path.nil).1] at t
    exact t
  intro v hv
  induction hv with
  | refl =>
    intro d h
    have he : branch G d := by unfold branch; rw [h]; exact i.prop
    exact ⟨⟨d,he⟩,0,by change R (G.tail d); rw [h],Path.nil⟩
  | tail _ s ih =>
    obtain ⟨d,e,rfl⟩ := s
    intro c k
    obtain ⟨a,n,t,p⟩ := ih d e
    have tb : R (G.tail (back hd a).val) := Relation.ReflTransGen.tail t ⟨a,rfl,rfl⟩
    by_cases h : branch G c
    · have hh : branch G (G.rev d) := by unfold branch; rw [← k]; exact h
      have he := (Path.finish (ends hd a).2 hh (ends hd a).1 p).1
      refine ⟨⟨c,h⟩,0,?_,Path.nil⟩
      change R (G.tail c)
      change R (G.tail (G.rev (last hd a))) at tb
      rwa [k,← he]
    by_cases he : G.rev d = c
    · obtain ⟨l,u,q,hq⟩ := prolong hd a.prop p
      have hu := (Path.finish (ends hd a).2 hq (ends hd a).1 (p.append q)).1
      refine ⟨back hd a,l,tb,?_⟩
      change Path G (G.rev (last hd a)) l c
      rw [hu,← he]
      exact q.reverse
    unfold branch at h
    exact ⟨a,n+1,t,p.snoc ⟨k.symm,by have := hd (G.tail c); omega,he⟩⟩

def vertices [Fintype V] (G : DartGraph D V) := Finset.univ.filter (fun v => 3 ≤ G.degree v)

include hd in
theorem size_bounds [Fintype V] {m r : ℕ} (hm : Fintype.card D = 2*m)
    (hr : m+1 = Fintype.card V + r) :
    Fintype.card (Start G) + 2 = 2 * ((vertices G).card + r) ∧
    (vertices G).card + 2 ≤ 2*r ∧ Fintype.card (Start G) + 6 ≤ 6*r := by
  let p := fun v => 3 ≤ G.degree v
  have eq : ∑ v ∈ vertices G, G.degree v = Fintype.card (Start G) := by
    rw [← degree_sum (core hd)]
    simp only [vertices,Finset.sum_filter,degree_core]
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ p G.degree
  have hn : ∑ v ∈ Finset.univ with ¬p v, G.degree v =
      (Finset.univ.filter fun v => ¬p v).card * 2 := by
    rw [← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro v hv
    have : ¬3 ≤ G.degree v := (Finset.mem_filter.mp hv).2
    have := hd v
    omega
  have hc := Finset.card_filter_add_card_filter_not (s:=Finset.univ) p
  have lo := Finset.sum_le_sum (s:=vertices G)
    (fun v hv => show 3 ≤ G.degree v from (Finset.mem_filter.mp hv).2)
  rw [eq,Finset.sum_const,smul_eq_mul] at lo
  rw [hn,degree_sum] at h
  rw [Finset.card_univ] at hc
  change ∑ v ∈ Finset.univ with p v, G.degree v = _ at eq
  rw [eq] at h
  change (Finset.univ.filter p).card * 3 ≤ _ at lo
  change _ + 2 = 2 * ((Finset.univ.filter p).card + r) ∧ (Finset.univ.filter p).card + 2 ≤ _ ∧ _
  omega

end Kemeny.Strand
end CompressSource

noncomputable section WalkStrandSource
namespace Kemeny.Strand
open DartGraph FirstHit
variable {D V : Type*} [Fintype D] [DecidableEq V] {G : DartGraph D V}
variable (hd : MinTwo G)

theorem zero_iff (s : Pos hd) :
    branch G (pos hd s) ↔ s.2.val = 0 := by
  constructor
  · intro h
    exact (Path.unique s.1.prop h (segment hd s).1 Path.nil).2
  · rcases s with ⟨a,i⟩
    intro h
    have : i = 0 := Fin.ext h
    change branch G (pos hd ⟨a,i⟩)
    rw [this,pos_zero]
    exact a.prop

variable [DecidableEq D]

theorem kernel_explicit (a b : D) :
    G.kernel a b =
      if G.tail (G.rev a) = G.tail b ∧ G.rev a ≠ b then
        1 / ((G.degree (G.tail (G.rev a)) : ℝ) - 1) else 0 := by
  simp [DartGraph.kernel,outgoing,and_comm,eq_comm]

theorem kernel_step {a b : D} (s : step G a b) (c : D) :
    G.kernel a c = if b = c then 1 else 0 := by
  rw [kernel_explicit]
  split
  next h =>
    have e : step G a c := ⟨h.1,by rw [← h.1,s.1,s.2.1],h.2⟩
    rw [s.det e,s.1,s.2.1]
    norm_num
  next h =>
    split
    next he => subst c; exact (h ⟨s.1,s.2.2⟩).elim
    rfl

theorem kernel_last (a b : Start G) :
    G.kernel (last hd a) b.val = (core hd).kernel a b := by
  rw [kernel_explicit,kernel_explicit,degree_core]
  have h : 3 ≤ G.degree ((core hd).tail ((core hd).rev a)) := (ends hd a).2
  rw [ite_eq_left h]
  have he : (core hd).rev a ≠ b ↔ G.rev (last hd a) ≠ b.val :=
    not_congr Subtype.ext_iff
  simp only [he]
  rfl

theorem kernel_positions (s t : Pos hd) :
    G.kernel (pos hd s) (pos hd t) =
      ((core hd).expansion (core_min hd) (fun a => depth hd a + 1)
        (fun _ => Nat.succ_pos _)).transition s t := by
  rcases s with ⟨a,i⟩
  unfold Expansion.transition
  change _ = if h : i.val + 1 < depth hd a + 1 then
    (if (⟨a,⟨i.val+1,h⟩⟩ : Pos hd) = t then 1 else 0)
    else if t.2.val = 0 then (core hd).kernel a t.1 else 0
  split
  next h =>
    have hs := advance hd a i.val (by omega)
    rw [kernel_step hs]
    simp only [(pos_inj hd).eq_iff]
  next h =>
    have e : i = Fin.last (depth hd a) := Fin.ext (by simp; omega)
    rw [e,pos_last]
    split
    next h0 =>
      rcases t with ⟨b,j⟩
      have k : j = 0 := Fin.ext h0
      rw [k,pos_zero]
      exact kernel_last hd a b
    next h0 =>
      rw [kernel_explicit]
      split
      next he =>
        apply False.elim
        apply h0
        apply (zero_iff hd t).mp
        unfold branch
        rw [← he.1]
        exact (ends hd a).2
      rfl

end Kemeny.Strand
end WalkStrandSource

noncomputable section LegalStrandSource
namespace Kemeny.Strand
variable {D V : Type*} [Fintype D] [DecidableEq V] {G : DartGraph D V}

def Simple (C : DartGraph D V) :=
  (∀ i, C.tail i ≠ C.tail (C.rev i)) ∧
  ∀ i j, C.tail i = C.tail j → C.tail (C.rev i) = C.tail (C.rev j) → i = j

/-- Lengths are encoded as the number of internal vertices. -/
def Legal (C : DartGraph D V) (l : D → ℕ) :=
  (∀ a, C.tail a = C.tail (C.rev a) → 2 ≤ l a) ∧
  ∀ a b, C.tail a = C.tail b → C.tail (C.rev a) = C.tail (C.rev b) →
    l a = 0 → l b = 0 → a = b

variable (hd : MinTwo G)

theorem short_iff (a : Start G) : depth hd a = 0 ↔ branch G (G.rev a.val) := by
  constructor
  · intro he
    have p := (ends hd a).1
    rw [he] at p
    rw [← p.at_eq Path.nil]
    exact (ends hd a).2
  · intro h
    exact (Path.finish (ends hd a).2 h (ends hd a).1 Path.nil).2

theorem short_last {a : Start G} (h : depth hd a = 0) : last hd a = a.val := by
  have p := (ends hd a).1
  rw [h] at p
  exact p.at_eq Path.nil

theorem legal_of_simple (h : Simple G) : Legal (core hd) (depth hd) := by
  constructor
  · intro a ha
    change G.tail a.val = G.tail (G.rev (last hd a)) at ha
    have p := (ends hd a).1
    generalize depth hd a = n at *
    cases n with
    | zero =>
      rw [p.at_eq Path.nil] at ha
      exact (h.1 _ ha).elim
    | succ n =>
      cases n with
      | succ n => omega
      | zero =>
        cases p with
        | snoc q s =>
          cases q
          have t := h.2 (G.rev a.val) _ s.1 (by rw [G.invol]; exact ha)
          exact (s.2.2 t).elim
  · intro a b h₁ h₂ e f
    change G.tail (G.rev (last hd a)) = G.tail (G.rev (last hd b)) at h₂
    rw [short_last hd e,short_last hd f] at h₂
    exact Subtype.ext (h.2 _ _ h₁ h₂)

theorem escape (hc : G.Connected) (u : Start G) {S : V → Prop}
    {i : D} (hi : S (G.tail i))
    (cl : ∀ d, S (G.tail d) → S (G.tail (G.rev d))) :
    S (G.tail u.val) := by
  suffices ∀ v, Relation.ReflTransGen
      (fun v w => ∃ k, G.tail k = v ∧ G.tail (G.rev k) = w) (G.tail i) v →
      S v from this _ (hc i u.val)
  intro v hv
  induction hv with
  | refl => exact hi
  | tail _ e ih =>
    obtain ⟨d,rfl,rfl⟩ := e
    exact cl d ih

variable {i j : D}
include hd in
theorem incident (hc : G.Connected) (u : Start G)
    (hi : G.tail i = G.tail j) (hj : G.tail (G.rev i) = G.tail (G.rev j)) (ne : i ≠ j) :
    branch G i ∨ branch G (G.rev i) := by
  by_contra! h
  unfold branch at h
  have both {x y d : D} (hdeg : ¬3 ≤ G.degree (G.tail x)) (he : G.tail x = G.tail y)
      (hne : x ≠ y) (he' : G.tail d = G.tail x) :
      G.tail (G.rev d) = G.tail (G.rev x) ∨ G.tail (G.rev d) = G.tail (G.rev y) := by
    by_cases hx : x = d
    · exact Or.inl (by rw [hx])
    have := two (show G.degree (G.tail x) = 2 by have := hd (G.tail x); omega)
      he he'.symm hne hx
    exact Or.inr (by rw [this])
  have hh := escape hc u (S:=fun v => v = G.tail i ∨ v = G.tail (G.rev i)) (i:=i)
    (.inl rfl) (by
      intro d he
      rcases he with a|a
      · rcases both h.1 hi ne a with b|b
        · exact Or.inr b
        · exact Or.inr (b.trans hj.symm)
      · have e := both h.2 hj (G.rev.injective.ne ne) a
        rw [G.invol,G.invol] at e
        exact Or.inl (e.elim id (fun t => t.trans hi.symm)))
  have hu := u.prop
  unfold branch at hu
  rcases hh with e|e <;> rw [e] at hu <;> omega

theorem no_loop (hc : G.Connected) (u : Start G) (h : Legal (core hd) (depth hd))
    (i : D) : G.tail i ≠ G.tail (G.rev i) := by
  intro e
  have hh := incident hd hc u e (by rw [G.invol]; exact e.symm) (G.fixedFree i).symm
  have a : branch G i := hh.elim id (by unfold branch; rw [e]; exact id)
  let x : Start G := ⟨i,a⟩
  have z := (short_iff hd x).mpr (by change branch G (G.rev i); unfold branch; rw [← e]; exact a)
  have := h.1 x (by
    change G.tail i = G.tail (G.rev (last hd x))
    rw [short_last hd z]
    exact e)
  omega

theorem distinct (h : Legal (core hd) (depth hd)) (a : branch G i)
    (hi : G.tail i = G.tail j) (hj : G.tail (G.rev i) = G.tail (G.rev j)) : i = j := by
  let x : Start G := ⟨i,a⟩
  by_cases hb : branch G (G.rev i)
  · let y : Start G := ⟨j,by unfold branch; rw [← hi]; exact a⟩
    have e := (short_iff hd x).mpr hb
    have f := (short_iff hd y).mpr (by change branch G (G.rev j); unfold branch; rw [← hj]; exact hb)
    exact congrArg Subtype.val (h.2 x y hi (by
      change G.tail (G.rev (last hd x)) = G.tail (G.rev (last hd y))
      rw [short_last hd e, short_last hd f]
      exact hj) e f)
  by_contra ne
  unfold branch at hb
  have s : step G i (G.rev j) := ⟨hj,by rw [← hj]; have := hd (G.tail (G.rev i)); omega,
    G.rev.injective.ne ne⟩
  have hj' : branch G (G.rev (G.rev j)) := by rw [G.invol]; unfold branch; rw [← hi]; exact a
  obtain ⟨e,f⟩ := Path.finish (ends hd x).2 hj' (ends hd x).1 (Path.nil.snoc s)
  have := h.1 x (by
    change G.tail i = G.tail (G.rev (last hd x))
    rw [e,G.invol]
    exact hi)
  omega

theorem simple_iff (hc : G.Connected) (u : Start G) :
    Simple G ↔ Legal (core hd) (depth hd) := by
  refine ⟨legal_of_simple hd,fun h => ⟨no_loop hd hc u h,?_⟩⟩
  intro i j hi hj
  by_contra ne
  rcases incident hd hc u hi hj ne with t|t
  · exact ne (distinct hd h t hi hj)
  · exact ne (G.rev.injective (distinct hd h t hj (by rw [G.invol,G.invol]; exact hi)))

end Kemeny.Strand
end LegalStrandSource

noncomputable section StrandIsoSource
namespace Kemeny.Strand

/-- On incident vertices the tail equivalence relation determines the vertex map. -/
structure Iso {D V F W : Type*} (G : DartGraph D V) (H : DartGraph F W) where
  toDart : D ≃ F
  rev : ∀ d, toDart (G.rev d) = H.rev (toDart d)
  tails : ∀ i j, G.tail i = G.tail j ↔ H.tail (toDart i) = H.tail (toDart j)

variable {D V F W : Type*} {G : DartGraph D V} {H : DartGraph F W}
  [Fintype D] [Fintype F] [DecidableEq V] [DecidableEq W]
namespace Iso
variable (φ : Iso G H)

theorem degree (d : D) : G.degree (G.tail d) = H.degree (H.tail (φ.toDart d)) := by
  apply Finset.card_bij (fun i _ => φ.toDart i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (φ.tails i d).mp (Finset.mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => φ.toDart.injective h
  · intro i hi
    obtain ⟨j,rfl⟩ := φ.toDart.surjective i
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(φ.tails j d).mpr (Finset.mem_filter.mp hi).2⟩,rfl⟩

theorem branch_iff (i : D) : branch G i ↔ branch H (φ.toDart i) := by
  unfold branch
  rw [φ.degree]

theorem preserve {a b : D} {n : ℕ} (p : Path G a n b) :
    Path H (φ.toDart a) n (φ.toDart b) := by
  induction p with
  | nil => exact .nil
  | @snoc n b c _ s ih =>
    apply ih.snoc
    unfold step
    rw [← φ.rev,← φ.degree,← φ.tails]
    exact ⟨s.1,s.2.1,φ.toDart.injective.ne s.2.2⟩

def restrict := φ.toDart.subtypeEquiv φ.branch_iff

variable (hd : MinTwo G) (he : MinTwo H)

theorem terminal (a : Start G) :
    last he (φ.restrict a) = φ.toDart (last hd a) ∧
    depth he (φ.restrict a) = depth hd a := by
  apply Path.finish (ends he _).2 _ (ends he _).1 (φ.preserve (ends hd a).1)
  rw [← φ.rev,← φ.branch_iff]
  exact (ends hd a).2

def compress : Iso (core hd) (core he) where
  toDart := φ.restrict
  rev a := by
    apply Subtype.ext
    change φ.toDart (G.rev (last hd a)) = H.rev (last he (φ.restrict a))
    rw [φ.rev,(φ.terminal hd he a).1]
  tails i j := φ.tails i.val j.val

omit [Fintype D] [Fintype F] [DecidableEq V] [DecidableEq W] in
theorem legal (l : D → ℕ) (r : F → ℕ) (h : ∀ i, r (φ.toDart i) = l i) :
    Legal G l ↔ Legal H r := by
  unfold Legal
  simp only [φ.toDart.surjective.forall,← φ.rev,← φ.tails,h,φ.toDart.injective.eq_iff]

end Iso

variable {hd : MinTwo G} {he : MinTwo H}
variable (φ : Iso (core hd) (core he)) (h : ∀ i, depth he (φ.toDart i) = depth hd i)
def shiftPos : Pos hd ≃ Pos he :=
  Equiv.sigmaCongr φ.toDart (fun a => finCongr (congrArg Nat.succ (h a).symm))

theorem shift_eq (s : Pos hd) :
    (shiftPos φ h s).1 = φ.toDart s.1 ∧ (shiftPos φ h s).2.val = s.2.val := ⟨rfl,rfl⟩

def bar (s : Pos hd) : Pos hd :=
  ⟨back hd s.1,⟨depth hd s.1 - s.2.val, by rw [(backwards hd s.1).2]; exact Nat.lt_succ_of_le (Nat.sub_le _ _)⟩⟩

theorem same {s t : Pos hd} (e : s.1 = t.1) (f : s.2.val = t.2.val) : s = t := by
  rcases s with ⟨a,i⟩
  rcases t with ⟨b,j⟩
  cases show a = b from e
  cases Fin.ext (show i.val = j.val from f)
  rfl

theorem shift_bar (s : Pos hd) : shiftPos φ h (bar s) = bar (shiftPos φ h s) := by
  apply same
  · exact φ.rev _
  · change depth hd s.1 - s.2.val = depth he (φ.toDart s.1) - s.2.val
    rw [h]

theorem other (s t : Pos hd) :
    G.tail (pos hd s) = G.tail (pos hd t) ↔
      (s.2.val = 0 ∧ t.2.val = 0 ∧ G.tail s.1.val = G.tail t.1.val) ∨
      s = t ∨ (0 < s.2.val ∧ t.1 = back hd s.1 ∧ t.2.val = depth hd s.1 + 1 - s.2.val) := by
  rcases s with ⟨a,⟨i,hi⟩⟩
  change G.tail (pos hd ⟨a,⟨i,hi⟩⟩) = G.tail (pos hd t) ↔
    (i = 0 ∧ t.2.val = 0 ∧ G.tail a.val = G.tail t.1.val) ∨
    (⟨a,⟨i,hi⟩⟩ : Pos hd) = t ∨ (0 < i ∧ t.1 = back hd a ∧ t.2.val = depth hd a + 1 - i)
  cases i with
  | zero =>
    rw [show (⟨0,hi⟩ : Fin (depth hd a+1)) = 0 from rfl,pos_zero]
    constructor
    · intro e
      have ht : t.2.val = 0 := (zero_iff hd t).mp (by unfold branch; rw [← e]; exact a.prop)
      have et := same (s:=t) (t:=⟨t.1,0⟩) rfl ht
      rw [et,pos_zero] at e
      exact .inl ⟨rfl,ht,e⟩
    rintro (⟨_,k,e⟩|rfl|⟨h,_⟩)
    · have et := same (s:=t) (t:=⟨t.1,0⟩) rfl k
      rw [et,pos_zero]
      exact e
    · rw [pos_zero]
    · omega
  | succ i =>
    let s : Pos hd := ⟨a,⟨i+1,hi⟩⟩
    let r : Pos hd := ⟨a,⟨i,by omega⟩⟩
    have st : step G (pos hd r) (pos hd s) := advance hd a i (by omega)
    have f : pos hd (bar r) = G.rev (pos hd r) := flip hd r
    constructor
    · intro e
      by_cases ht : s = t
      · exact .inr (.inl ht)
      have he := two st.2.1 st.1.symm e st.2.2.symm ((pos_inj hd).ne ht)
      have eq : t = bar r := pos_inj hd (he.symm.trans f.symm)
      subst t
      exact .inr (.inr ⟨by omega,rfl,show depth hd a - i = depth hd a + 1 - (i+1) by omega⟩)
    rintro (⟨h,_⟩|rfl|⟨_,e,k⟩)
    · omega
    · rfl
    · have ht : t = bar r := same e (show t.2.val = depth hd a - i by omega)
      rw [ht,f]
      exact st.1.symm


theorem shift_tail (s t : Pos hd) :
    G.tail (pos hd s) = G.tail (pos hd t) ↔
      H.tail (pos he (shiftPos φ h s)) = H.tail (pos he (shiftPos φ h t)) := by
  have hb : φ.toDart (back hd s.1) = back he (φ.toDart s.1) := φ.rev _
  have ht : G.tail s.1.val = G.tail t.1.val ↔
      H.tail (φ.toDart s.1).val = H.tail (φ.toDart t.1).val := φ.tails _ _
  simp only [other,(shift_eq φ h _).1,(shift_eq φ h _).2,
    ← hb,h,← ht,φ.toDart.injective.eq_iff,(shiftPos φ h).injective.eq_iff]

variable (gc : G.Connected) (hc : H.Connected) (a : Start G)

def liftDarts := ((index hd gc a).symm.trans (shiftPos φ h)).trans
  (index he hc (φ.toDart a))

theorem lift_pos (s : Pos hd) :
    liftDarts φ h gc hc a (pos hd s) = pos he (shiftPos φ h s) := by
  change (index he hc (φ.toDart a)) (shiftPos φ h ((index hd gc a).symm
    ((index hd gc a) s))) = _
  rw [Equiv.symm_apply_apply]
  rfl

def liftIso : Iso G H where
  toDart := liftDarts φ h gc hc a
  rev d := by
    obtain ⟨s,rfl⟩ := pos_surj hd gc a d
    have hf : pos hd (bar s) = G.rev (pos hd s) := flip hd s
    rw [← hf,lift_pos,lift_pos,shift_bar]
    exact flip he _
  tails d e := by
    obtain ⟨s,rfl⟩ := pos_surj hd gc a d
    obtain ⟨t,rfl⟩ := pos_surj hd gc a e
    rw [lift_pos,lift_pos]
    exact shift_tail φ h s t

include gc hc a in
theorem classify :
    Nonempty (Iso G H) ↔
      ∃ ψ : Iso (core hd) (core he), ∀ i, depth he (ψ.toDart i) = depth hd i := by
  constructor
  · rintro ⟨ψ⟩
    exact ⟨ψ.compress hd he,fun i => (ψ.terminal hd he i).2⟩
  · rintro ⟨ψ,k⟩
    exact ⟨liftIso ψ k gc hc a⟩

end Kemeny.Strand
end StrandIsoSource

noncomputable section SubdivideSource
/- An actual inverse construction with no unused vertex labels. -/

namespace Kemeny.Subdivide
open Strand DartGraph

variable {A V : Type*} (C : DartGraph A V) (l : A → ℕ)
  (hl : ∀ a, l (C.rev a) = l a)
abbrev Site := Σ a, Fin (l a + 1)

def start (a : A) : Site l := ⟨a,0⟩
def finish (a : A) : Site l := ⟨a,Fin.last (l a)⟩

variable {C l}

theorem ext {s t : Site l} (a : s.1 = t.1) (b : s.2.val = t.2.val) : s = t := by
  rcases s with ⟨i,u⟩
  rcases t with ⟨j,v⟩
  cases show i = j from a
  cases Fin.ext (show u.val = v.val from b)
  rfl

def flipSite (s : Site l) : Site l :=
  ⟨C.rev s.1,⟨l s.1 - s.2.val,by rw [hl]; exact Nat.lt_succ_of_le (Nat.sub_le _ _)⟩⟩

theorem flip_invol : Function.Involutive (flipSite hl) := by
  intro s
  refine ext (C.invol s.1) ?_
  change l (C.rev s.1) - (l s.1 - s.2.val) = s.2.val
  rw [hl]
  omega

def twin (s : Site l) : Site l :=
  if h : s.2.val = 0 then s else
    ⟨C.rev s.1,⟨l s.1 + 1 - s.2.val,by rw [hl]; exact Nat.sub_lt (Nat.succ_pos _) (Nat.pos_of_ne_zero h)⟩⟩

theorem twin_props {s : Site l} (h : s.2.val ≠ 0) :
    (twin hl s).1 = C.rev s.1 ∧ (twin hl s).2.val = l s.1 + 1 - s.2.val ∧
    (twin hl s).2.val ≠ 0 ∧ twin hl s ≠ s := by
  unfold twin
  rw [dite_eq_right h]
  exact ⟨rfl,rfl,show l s.1 + 1 - s.2.val ≠ 0 by omega,
    fun e => C.fixedFree s.1 (congrArg Sigma.fst e)⟩

theorem twin_invol : Function.Involutive (twin hl) := by
  intro s
  by_cases h : s.2.val = 0
  · have e : twin hl s = s := by unfold twin; rw [dite_eq_left h]
    rw [e,e]
  obtain ⟨e,k,u,_⟩ := twin_props hl h
  obtain ⟨f,j,_⟩ := twin_props hl u
  apply ext
  · rw [f,e,C.invol]
  rw [j,k,e,hl]
  omega

variable [DecidableEq A]

def label (s : Site l) : V ⊕ Finset (Site l) :=
  if s.2.val = 0 then .inl (C.tail s.1) else .inr {s,twin hl s}

def graph : DartGraph (Site l) (Set.range (label hl)) where
  tail s := ⟨label hl s,s,rfl⟩
  rev := ⟨flipSite hl,flipSite hl,flip_invol hl,flip_invol hl⟩
  invol := flip_invol hl
  fixedFree s h := C.fixedFree s.1 (congrArg Sigma.fst h)

theorem tails (s t : Site l) :
    (graph hl).tail s = (graph hl).tail t ↔ label hl s = label hl t :=
  Subtype.ext_iff

theorem tails_start (a b : A) :
    (graph hl).tail (start l a) = (graph hl).tail (start l b) ↔ C.tail a = C.tail b := by
  simp [tails,label,start]

theorem tails_int {s : Site l} (h : s.2.val ≠ 0) (t : Site l) :
    (graph hl).tail t = (graph hl).tail s ↔ t = s ∨ t = twin hl s := by
  rw [tails]
  constructor
  · intro e
    unfold label at e
    rw [ite_eq_right h] at e
    split at e
    · simp at e
    have hm : t ∈ ({s,twin hl s} : Finset (Site l)) := by rw [← Sum.inr.inj e]; simp
    simpa using hm
  rintro (rfl|rfl)
  · rfl
  simp [label,h,(twin_props hl h).2.2.1,twin_invol hl s,Finset.pair_comm]

variable [Fintype A] [DecidableEq V]

theorem inner_degree {s : Site l} (h : s.2.val ≠ 0) :
    (graph hl).degree ((graph hl).tail s) = 2 := by
  have e : (graph hl).outgoing ((graph hl).tail s) = {s,twin hl s} := by
    ext t
    simp [outgoing,tails_int hl h]
  rw [degree,e]
  exact Finset.card_pair (twin_props hl h).2.2.2.symm

theorem outer_degree (a : A) :
    (graph hl).degree ((graph hl).tail (start l a)) = C.degree (C.tail a) := by
  symm
  apply Finset.card_bij (fun b _ => start l b)
  · intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(tails_start hl b a).mpr (Finset.mem_filter.mp hb).2⟩
  · exact fun _ _ _ _ e => congrArg Sigma.fst e
  · intro b hb
    have he := (Finset.mem_filter.mp hb).2
    have hz : b.2.val = 0 := by
      by_contra h
      rw [tails] at he
      simp [label,h,start] at he
    have e : start l b.1 = b := ext rfl hz.symm
    refine ⟨b.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e⟩
    apply (tails_start hl _ _).mp
    rwa [e]

variable (h3 : C.MinThree)
include h3 in
theorem min_two : MinTwo (graph hl) := by
  rintro ⟨_,s,rfl⟩
  change 2 ≤ (graph hl).degree ((graph hl).tail s)
  by_cases h : s.2.val = 0
  · have e : start l s.1 = s := ext rfl h.symm
    rw [← e,outer_degree]
    exact le_trans (by decide) (h3 _)
  rw [inner_degree hl h]

def starts : A ≃ Start (graph hl) := by
  have hp (a) : branch (graph hl) (start l a) := by
    unfold branch
    rw [outer_degree]
    exact h3 a
  apply Equiv.ofBijective (fun a => ⟨start l a,hp a⟩)
  constructor
  · intro a b h
    exact congrArg Sigma.fst (congrArg Subtype.val h)
  intro s
  have he : s.val.2.val = 0 := by
    by_contra h
    have := s.prop
    unfold branch at this
    rw [inner_degree hl h] at this
    omega
  exact ⟨s.val.1,Subtype.ext (ext rfl he.symm)⟩


omit [Fintype A] [DecidableEq V] in
theorem rev_finish (a : A) :
    (graph hl).rev (finish l a) = start l (C.rev a) := by
  exact ext rfl (show l a - l a = 0 from Nat.sub_self _)

theorem next_step (a : A) (i : ℕ) (hi : i < l a) :
    step (graph hl) ⟨a,⟨i,Nat.lt_succ_of_lt hi⟩⟩ ⟨a,⟨i+1,Nat.succ_lt_succ hi⟩⟩ := by
  let t : Site l := ⟨a,⟨i+1,by omega⟩⟩
  have h : t.2.val ≠ 0 := Nat.succ_ne_zero i
  have ht := twin_props hl h
  have eq : (graph hl).rev ⟨a,⟨i,by omega⟩⟩ = twin hl t := by
    refine ext ht.1.symm ?_
    rw [ht.2.1]
    change l a - i = l a + 1 - (i+1)
    omega
  exact ⟨(tails_int hl h _).mpr (.inr eq),inner_degree hl h,eq ▸ ht.2.2.2⟩

theorem along (a : A) (i : ℕ) (hi : i ≤ l a) :
    Path (graph hl) (start l a) i ⟨a,⟨i,Nat.lt_succ_of_le hi⟩⟩ := by
  induction i with
  | zero => exact Path.nil
  | succ i ih => exact (ih (by omega)).snoc (next_step hl a i (by omega))

theorem recover (a : A) :
    last (min_two hl h3) (starts hl h3 a) = finish l a ∧
    depth (min_two hl h3) (starts hl h3 a) = l a := by
  apply Path.finish (ends _ _).2 _ (ends _ _).1 (along hl a (l a) le_rfl)
  rw [rev_finish]
  exact (starts hl h3 (C.rev a)).prop

def recoverIso : Iso C (core (min_two hl h3)) where
  toDart := starts hl h3
  rev a := by
    apply Subtype.ext
    change start l (C.rev a) = (graph hl).rev (last (min_two hl h3) (starts hl h3 a))
    rw [(recover hl h3 a).1,rev_finish]
  tails i j := (tails_start hl i j).symm

end Kemeny.Subdivide
end SubdivideSource

noncomputable section RoundTripSource
namespace Kemeny.Subdivide
open Strand DartGraph
variable {D V : Type*} {G : DartGraph D V}
def route (G : DartGraph D V) := Relation.ReflTransGen
    (fun v w => ∃ k, G.tail k = v ∧ G.tail (G.rev k) = w)

theorem opposite {v w : V} (p : route G v w) : route G w v := by
  induction p with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨k,rfl,rfl⟩ := h
    exact Relation.ReflTransGen.head ⟨G.rev k,rfl,by rw [G.invol]⟩ ih

variable [Fintype D] [DecidableEq V]
theorem walk {a b : D} {n : ℕ} (p : Path G a n b) : route G (G.tail a) (G.tail b) := by
  induction p with
  | nil => exact .refl
  | @snoc n b c _ h ih => exact Relation.ReflTransGen.tail ih ⟨b,rfl,h.1⟩

variable [DecidableEq D] {l : D → ℕ} (hl : ∀ a, l (G.rev a) = l a)
theorem cross (a : D) : route (graph hl) ((graph hl).tail (start l a))
    ((graph hl).tail (start l (G.rev a))) :=
  Relation.ReflTransGen.tail (walk (along hl a (l a) le_rfl))
    ⟨finish l a,rfl,by rw [rev_finish]⟩

theorem connected (hc : G.Connected) : (graph hl).Connected := by
  rintro ⟨a,i⟩ ⟨b,j⟩
  have x := opposite (walk (along hl a i.val (Nat.le_of_lt_succ i.isLt)))
  have y := walk (along hl b j.val (Nat.le_of_lt_succ j.isLt))
  suffices ∀ v, route G (G.tail a) v → ∀ d, G.tail d = v →
      route (graph hl) ((graph hl).tail (start l a)) ((graph hl).tail (start l d)) by
    exact x.trans ((this _ (hc a b) b rfl).trans y)
  intro v h
  induction h with
  | refl =>
    intro d e
    rw [(tails_start hl d a).mpr e]
    exact .refl
  | tail _ k ih =>
    obtain ⟨u,rfl,rfl⟩ := k
    intro d e
    rw [(tails_start hl d (G.rev u)).mpr e]
    exact (ih u rfl).trans (cross hl u)

variable (h3 : G.MinThree)

include h3 in
theorem roundtrip (hc : G.Connected) (a : D) :
    Simple (graph hl) ↔ Legal G l := by
  rw [simple_iff (min_two hl h3) (connected hl hc) (starts hl h3 a)]
  exact ((recoverIso hl h3).legal l _ (fun i => (recover hl h3 i).2)).symm

theorem reverse_roundtrip (hd : MinTwo G) (hc : G.Connected) (a : Start G) :
    Nonempty (Iso G (graph (C:=core hd) (l:=depth hd) (fun i => (backwards hd i).2))) := by
  let hh : ∀ i, depth hd ((core hd).rev i) = depth hd i := fun i => (backwards hd i).2
  apply (classify (hd:=hd) (he:=min_two hh (core_min hd)) hc (connected hh (core_conn hd hc)) a).mpr
  exact ⟨recoverIso hh (core_min hd),fun i => (recover hh (core_min hd) i).2⟩

omit [DecidableEq D] [DecidableEq V] in
theorem total (l : D → ℕ) : Fintype.card (Site l) = ∑ i, (l i + 1) := by
  simp [Site,Fintype.card_sigma]

end Kemeny.Subdivide
end RoundTripSource

noncomputable section PairEdgesSource
namespace Kemeny.PairEdges
open Strand DartGraph

variable {D V : Type*} (G : DartGraph D V) [Fintype D]

def rank (i : D) := (Fintype.equivFin D) i
def chosen (d : D) := rank d < rank (G.rev d)
instance : DecidablePred (chosen G) := fun d =>
  inferInstanceAs (Decidable (rank d < rank (G.rev d)))
abbrev Edge := {a // chosen G a}

theorem complement (a : D) : chosen G (G.rev a) ↔ ¬ chosen G a := by
  unfold chosen
  rw [G.invol]
  exact ⟨fun h => not_lt_of_ge h.le,fun h => lt_of_le_of_ne (not_lt.mp h)
    (fun e => G.fixedFree _ ((Fintype.equivFin D).injective e))⟩

def pick (d : Edge G × Bool) := if d.2 then G.rev d.1.val else d.1.val

def paired : Edge G × Bool ≃ D := by
  apply Equiv.ofBijective (pick G)
  constructor
  · rintro ⟨a,x⟩ ⟨b,y⟩ e
    cases x <;> cases y <;> simp [pick] at e
    · rw [Subtype.ext e]
    · exact ((complement G b.val).mp (e ▸ a.prop) b.prop).elim
    · exact ((complement G a.val).mp (e.symm ▸ b.prop) a.prop).elim
    · rw [Subtype.ext e]
  intro d
  by_cases h : chosen G d
  · exact ⟨(⟨d,h⟩,false),rfl⟩
  exact ⟨(⟨G.rev d,(complement G d).mpr h⟩,true),G.invol d⟩

def pairGraph : DartGraph (Edge G × Bool) V where
  tail d := G.tail (paired G d)
  rev := Equiv.prodCongr (Equiv.refl _) (⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩ : Bool ≃ Bool)
  invol := by rintro ⟨d,b⟩; cases b <;> rfl
  fixedFree := by rintro ⟨d,b⟩ h; cases b <;> cases h

def pairIso : Iso (pairGraph G) G where
  toDart := paired G
  tails _ _ := Iff.rfl
  rev := by
    rintro ⟨a,b⟩
    cases b
    · rfl
    · exact (G.invol a.val).symm

theorem factor (f : D → ℕ) (hf : ∀ a, f (G.rev a) = f a) (d : Edge G × Bool) :
    f (paired G d) = f d.1.val := by
  rcases d with ⟨a,b⟩
  cases b
  · rfl
  exact hf _

theorem total (f : D → ℕ) (hf : ∀ a, f (G.rev a) = f a) :
    ∑ d, f d = 2 * ∑ e : Edge G, f e.val := by
  rw [← Equiv.sum_comp (paired G) f]
  simp only [factor G f hf,Fintype.sum_prod_type]
  simp [two_mul,Finset.sum_add_distrib]

theorem count : Fintype.card D = 2 * Fintype.card (Edge G) := by
  rw [← Fintype.card_congr (paired G), Fintype.card_prod,Fintype.card_bool,Nat.mul_comm]

variable [DecidableEq V]
theorem paired_min (h : G.MinThree) : (pairGraph G).MinThree := by
  intro d
  rw [(pairIso G).degree]
  exact h _

omit [DecidableEq V] in
theorem paired_conn (h : G.Connected) : (pairGraph G).Connected := by
  intro i j
  have s := h (paired G i) (paired G j)
  change Subdivide.route (pairGraph G) (G.tail (paired G i)) (G.tail (paired G j))
  generalize G.tail (paired G j) = v at s ⊢
  induction s with
  | refl => exact .refl
  | tail _ t ih =>
    obtain ⟨d,rfl,rfl⟩ := t
    obtain ⟨k,rfl⟩ := (paired G).surjective d
    exact Relation.ReflTransGen.tail ih ⟨k,rfl,congrArg G.tail ((pairIso G).rev k)⟩

end Kemeny.PairEdges
end PairEdgesSource

noncomputable section RankCountSource
namespace Kemeny.Strand
open DartGraph
variable {D V E W : Type*} [Fintype D] [Fintype V] [DecidableEq V]
  [Fintype E] [Fintype W] [DecidableEq W]
  {G : DartGraph D V} {H : DartGraph E W}

theorem card_balance (hd : MinTwo G) :
    Fintype.card D + 2 * (vertices G).card = Fintype.card (Start G) + 2 * Fintype.card V := by
  have hh (v) : G.degree v + (if 3 ≤ G.degree v then 2 else 0) = (core hd).degree v + 2 := by
    rw [degree_core]
    split <;> have := hd v <;> omega
  have he := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ) (fun v _ => hh v)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,degree_sum,degree_sum,← Finset.sum_filter,
    Finset.sum_const,Finset.sum_const,Finset.card_univ,smul_eq_mul,smul_eq_mul] at he
  unfold vertices
  omega

theorem vertex_dart {v : V} (hv : v ∈ vertices G) : ∃ i, G.tail i = v := by
  have h : 3 ≤ G.degree v := (Finset.mem_filter.mp hv).2
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (G.outgoing v).card from lt_of_lt_of_le (by decide) h)
  exact ⟨i,(Finset.mem_filter.mp hi).2⟩

theorem Iso.count (φ : Iso G H) : (vertices G).card = (vertices H).card := by
  let f (v) (h : v ∈ vertices G) := (vertex_dart h).choose
  have eq (v) (h : v ∈ vertices G) : G.tail (f v h) = v := (vertex_dart h).choose_spec
  apply Finset.card_bij (fun v h => H.tail (φ.toDart (f v h)))
  · intro v h
    apply Finset.mem_filter.mpr
    rw [← φ.degree,eq v h]
    exact ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
  · intro v h w k e
    have := (φ.tails _ _).mpr e
    rwa [eq v h,eq w k] at this
  · intro w k
    obtain ⟨i,rfl⟩ := vertex_dart k
    obtain ⟨a,rfl⟩ := φ.toDart.surjective i
    have hh : G.tail a ∈ vertices G := by
      apply Finset.mem_filter.mpr
      rw [φ.degree]
      exact ⟨Finset.mem_univ _,(Finset.mem_filter.mp k).2⟩
    exact ⟨G.tail a,hh,(φ.tails _ _).mp (eq _ hh)⟩

theorem vertex_core (hd : MinTwo G) : vertices (core hd) = vertices G := by
  ext v
  simp only [vertices,Finset.mem_filter,degree_core]
  split <;> simp_all

open Subdivide
variable [DecidableEq D] {l : D → ℕ} (hl : ∀ a, l (G.rev a) = l a)

theorem expanded_count (h3 : G.MinThree) [Fintype (Set.range (label hl))] :
    Fintype.card (Site l) + 2 * (vertices G).card =
      Fintype.card D + 2 * Fintype.card (Set.range (label hl)) := by
  have he := (recoverIso hl h3).count
  rw [vertex_core] at he
  rw [he,card_balance (min_two hl h3),Fintype.card_congr (starts hl h3)]

end Kemeny.Strand
end RankCountSource

noncomputable section GraphKSource
/- Direct first-hit expectations on the uncompressed graph. -/

namespace Kemeny.GraphK
open FirstHit Strand DartGraph

variable {D V A W : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]
  [Fintype A] [DecidableEq A] (G : DartGraph D V)

def avoid (t : D) : ℕ → D → ℝ
  | 0, s => if s = t then 0 else 1
  | n+1, s => if s = t then 0 else act G.kernel (avoid t n) s

def value (s : D) : ℝ :=
  (∑ t, sSup (Set.range fun n => ∑ k ∈ Finset.range n, avoid G t k s)) / Fintype.card D

variable (E : Expansion A) (φ : E.State ≃ D)
  (hp : ∀ i j, G.kernel (φ i) (φ j) = E.transition i j)

include hp in
theorem survival (t s : E.State) (k : ℕ) :
    avoid G (φ t) k (φ s) = E.chain.survival t k s := by
  induction k generalizing s with
  | zero => simp [avoid,Chain.survival]
  | succ k ih =>
    rw [avoid,Chain.survival,← E.transition_step]
    simp only [φ.injective.eq_iff,act]
    rw [← Equiv.sum_comp φ (fun j => G.kernel (φ s) j * avoid G (φ t) k j)]
    simp only [hp,ih]

include hp in
theorem value_eq (s : E.State) : value G (φ s) = E.kemeny s := by
  unfold value Expansion.kemeny
  rw [← Fintype.card_congr φ,E.total_eq_card]
  congr 1
  rw [← Equiv.sum_comp φ]
  simp only [survival G E φ hp,Chain.meanHit,Chain.trunc]

variable [DecidableEq W] {G} {C : DartGraph A W}

theorem kernel_iso (ψ : Iso C G) (i j : A) :
    G.kernel (ψ.toDart i) (ψ.toDart j) = C.kernel i j := by
  simp only [kernel_explicit,← ψ.rev,← ψ.tails,← ψ.degree,ne_eq,ψ.toDart.injective.eq_iff]


variable {hd : MinTwo G} (ψ : Iso C (core hd))
  (hx : ∀ i, E.x i = depth hd (ψ.toDart i) + 1)
  (hP : ∀ i j, E.P i j = C.kernel i j)

def reindex : E.State ≃ Pos hd :=
  Equiv.sigmaCongr ψ.toDart (fun i => finCongr (hx i))

include hx hP in
theorem represent (s t : E.State) :
    G.kernel (pos hd (reindex E ψ hx s)) (pos hd (reindex E ψ hx t)) = E.transition s t := by
  rw [kernel_positions]
  unfold Expansion.transition
  have u : (reindex E ψ hx s).2.val = s.2.val := rfl
  have v : (reindex E ψ hx t).2.val = t.2.val := rfl
  have hs : (reindex E ψ hx s).1 = ψ.toDart s.1 := rfl
  split
  next h =>
    change (reindex E ψ hx s).2.val + 1 < depth hd (reindex E ψ hx s).1 + 1 at h
    have h' : s.2.val + 1 < E.x s.1 := by rwa [u,hs,← hx] at h
    rw [dite_eq_left h']
    let r : E.State := ⟨s.1,⟨s.2.val+1,h'⟩⟩
    have e : (⟨(reindex E ψ hx s).1,⟨(reindex E ψ hx s).2.val+1,h⟩⟩ : Pos hd)
        = reindex E ψ hx r := same rfl rfl
    split
    next ht => exact (ite_eq_left ((reindex E ψ hx).injective (e.symm.trans ht))).symm
    next ht =>
      have ne : r ≠ t := fun k => ht (e.trans (congrArg (reindex E ψ hx) k))
      exact (ite_eq_right ne).symm
  next h =>
    change ¬ (reindex E ψ hx s).2.val + 1 < depth hd (reindex E ψ hx s).1 + 1 at h
    have h' : ¬ s.2.val + 1 < E.x s.1 := by rwa [u,hs,← hx] at h
    rw [dite_eq_right h']
    exact if_congr (by rfl) ((kernel_iso ψ s.1 t.1).trans (hP _ _).symm) rfl

include hx hP in
theorem realizes (hc : G.Connected) (a : A) :
    ∃ f : E.State ≃ D, ∀ s, value G (f s) = E.kemeny s := by
  let f := (reindex E ψ hx).trans (index hd hc (ψ.toDart a))
  exact ⟨f,value_eq G E f (represent E ψ hx hP)⟩

end Kemeny.GraphK
end GraphKSource

noncomputable section OffsetsSource
/-!
# Integer optimizers along an arithmetic progression

For lengths of total size `r + k * L`, subtract the integral vector `k * (L p)`.
The resulting integer coordinates have a fixed sum and expanding feasible sets.
The loss consists of a linear penalty and a coercive remainder. All minimizers,
including ties, eventually come from one fixed finite nonempty set.
-/

namespace Kemeny.Offsets

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

private theorem common_threshold {X : Type*} (s : Finset X) (P : ℕ → X → Prop)
    (h : ∀ x ∈ s, ∃ N, ∀ k ≥ N, P k x) :
    ∃ N, ∀ k ≥ N, ∀ x ∈ s, P k x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨n, hn⟩ := h x (Finset.mem_insert_self x s)
    obtain ⟨m, hm⟩ := ih fun y hy => h y (Finset.mem_insert_of_mem hy)
    refine ⟨max n m, ?_⟩
    intro k hk y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hn k (le_trans (le_max_left _ _) hk)
    · exact hm k (le_trans (le_max_right _ _) hk) y hy

/-- On expanding feasible sets with a zero-penalty competitor and a finite
sublevel bound, every sufficiently late minimizer has zero penalty. The same
finite nonempty family attains the common minimum at all later steps. -/
theorem eventual_minimizers {X : Type*} (F : ℕ → X → Prop) (c f : X → R) (m : ℕ → ℕ)
    (hm : ∀ k, k ≤ m k)
    (hmono : ∀ {j k x}, j ≤ k → F j x → F k x)
    (hc : ∀ {k x}, F k x → 0 ≤ c x)
    (hbase : ∃ x, (∃ k, F k x) ∧ c x = 0)
    (hfinite : ∀ B, ∃ s : Finset X, ∀ x, (∃ k, F k x) → f x ≤ B → x ∈ s) :
    ∃ (S : Finset X) (v : R) (N : ℕ), S.Nonempty ∧ ∀ k ≥ N,
      (∀ x ∈ S, F k x ∧ c x = 0 ∧ f x = v) ∧
      ∀ x, F k x → (m k : R) * c x + f x ≤ v → x ∈ S := by
  classical
  obtain ⟨a, ha, hca⟩ := hbase
  obtain ⟨s, hs⟩ := hfinite (f a)
  let Z := s.filter fun x => (∃ j, F j x) ∧ c x = 0
  have haZ : a ∈ Z := Finset.mem_filter.mpr ⟨hs a ha le_rfl, ha, hca⟩
  obtain ⟨u, hu, hmin⟩ := Z.exists_min_image f ⟨a, haZ⟩
  let S := Z.filter fun x => f x = f u
  have hS : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
  obtain ⟨n, hn⟩ := common_threshold S F (by
    intro x hx
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
    exact ⟨j, fun _ hk => hmono hk hj⟩)
  obtain ⟨l, hl⟩ := common_threshold s
    (fun k x => 0 < c x → f a < (m k : R) * c x + f x) (by
      intro x _
      by_cases hpos : 0 < c x
      · obtain ⟨t, ht⟩ := exists_nat_gt ((f a - f x) / c x)
        refine ⟨t, fun k hk _ => ?_⟩
        have htk : (t : R) ≤ m k := by exact_mod_cast le_trans hk (hm k)
        exact sub_lt_iff_lt_add.mp ((div_lt_iff₀ hpos).mp (ht.trans_le htk))
      · exact ⟨0, fun _ _ h => (hpos h).elim⟩)
  refine ⟨S, f u, max n l, hS, ?_⟩
  intro k hk
  constructor
  · intro x hx
    obtain ⟨hxZ, heq⟩ := Finset.mem_filter.mp hx
    exact ⟨hn k (le_trans (le_max_left _ _) hk) x hx, (Finset.mem_filter.mp hxZ).2.2, heq⟩
  · intro x hx hcost
    have hle : f x ≤ f u :=
      le_trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hc hx))) hcost
    have hxs := hs x ⟨k, hx⟩ (hle.trans (hmin a haZ))
    have hz : c x = 0 := by
      by_contra h
      have hgt := hl k (le_trans (le_max_right _ _) hk) x hxs (lt_of_le_of_ne (hc hx) (Ne.symm h))
      exact (not_lt_of_ge (hcost.trans (hmin a haZ))) hgt
    have hxZ : x ∈ Z := Finset.mem_filter.mpr ⟨hxs, ⟨k, hx⟩, hz⟩
    exact Finset.mem_filter.mpr ⟨hxZ, le_antisymm hle (hmin x hxZ)⟩

variable {ι : Type*} [Fintype ι]

/-- Data of one residue class. `q` is the integral step `L p`. The bound on
`D` is required only on the hyperplane of zero-sum displacements. -/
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

def mass (k : ℕ) : ℕ := A.r + k * A.L

def translate (k : ℕ) (x : ι → ℤ) (i : ι) : ℤ := x i + k * A.q i

def feasible (k : ℕ) (l : ι → ℤ) : Prop :=
  ∑ i, l i = (A.mass k : ℤ) ∧ ∀ i, A.b i ≤ l i

def penalty (l : ι → ℤ) : R := ∑ i, A.g i * ((l i : R) - A.b i)

def displacement (m : ℕ) (l : ι → ℤ) (i : ι) : R := (l i : R) - m * A.p i

def loss (k : ℕ) (l : ι → ℤ) : R :=
  A.mass k * A.penalty l + A.D (A.displacement (A.mass k) l)

def optimal (k : ℕ) (l : ι → ℤ) : Prop :=
  A.feasible k l ∧ ∀ l', A.feasible k l' → A.loss k l ≤ A.loss k l'

omit [Archimedean R] [IsStrictOrderedRing R] in
theorem mass_ge (k : ℕ) : k ≤ A.mass k :=
  (Nat.le_mul_of_pos_right k A.period_pos).trans (Nat.le_add_left _ _)

omit [Archimedean R] in
theorem q_nonneg (i : ι) : 0 ≤ A.q i := by
  apply (Int.cast_le (R := R)).mp
  rw [Int.cast_zero, A.integral]
  exact mul_nonneg (Nat.cast_nonneg _) (A.p_nonneg i)

omit [Archimedean R] in
theorem q_sum : ∑ i, A.q i = (A.L : ℤ) := by
  apply Int.cast_injective (α := R)
  rw [Int.cast_sum]
  simp_rw [A.integral, ← Finset.mul_sum, A.p_sum, mul_one, Int.cast_natCast]

omit [Archimedean R] [IsStrictOrderedRing R] in
theorem translate_surjective (k : ℕ) : Function.Surjective (A.translate k) := by
  intro l
  exact ⟨fun i => l i - k * A.q i, funext fun _ => sub_add_cancel _ _⟩

omit [Archimedean R] in
theorem feasible_translate (k : ℕ) (x : ι → ℤ) :
    A.feasible k (A.translate k x) ↔
      ∑ i, x i = (A.r : ℤ) ∧ ∀ i, A.b i ≤ x i + k * A.q i := by
  simp only [feasible, translate, mass, Finset.sum_add_distrib, ← Finset.mul_sum,
    A.q_sum, Nat.cast_add, Nat.cast_mul, add_left_inj]

omit [Archimedean R] in
theorem feasible_mono {j k : ℕ} {x : ι → ℤ} (hjk : j ≤ k)
    (hj : A.feasible j (A.translate j x)) : A.feasible k (A.translate k x) := by
  rw [A.feasible_translate] at hj ⊢
  exact ⟨hj.1, fun i => (hj.2 i).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hjk) (A.q_nonneg i)) _)⟩

omit [Archimedean R] in
theorem penalty_nonneg {k : ℕ} {l : ι → ℤ} (hl : A.feasible k l) : 0 ≤ A.penalty l := by
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (A.g_nonneg i) (sub_nonneg.mpr (Int.cast_le.mpr (hl.2 i)))

omit [Archimedean R] [IsStrictOrderedRing R] in
theorem penalty_translate (k : ℕ) (x : ι → ℤ) : A.penalty (A.translate k x) = A.penalty x := by
  have heq (i : ι) : A.g i * ((A.translate k x i : R) - A.b i) =
      A.g i * ((x i : R) - A.b i) + ((k : R) * A.L) * (A.g i * A.p i) := by
    simp only [translate, Int.cast_add, Int.cast_mul, Int.cast_natCast, A.integral]
    ring
  simp only [penalty, heq, Finset.sum_add_distrib, ← Finset.mul_sum, A.complementary,
    mul_zero, add_zero]

omit [Archimedean R] [IsStrictOrderedRing R] in
theorem displacement_translate (k : ℕ) (x : ι → ℤ) :
    A.displacement (A.mass k) (A.translate k x) = A.displacement A.r x := by
  funext i
  simp only [displacement, mass, translate, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    A.integral, Nat.cast_add, Nat.cast_mul]
  ring

omit [Archimedean R] [IsStrictOrderedRing R] in
theorem loss_translate (k : ℕ) (x : ι → ℤ) :
    A.loss k (A.translate k x) = A.mass k * A.penalty x + A.D (A.displacement A.r x) := by
  rw [loss, A.penalty_translate, A.displacement_translate]

omit [Archimedean R] in
theorem zero_penalty_competitor :
    ∃ x, (∃ k, A.feasible k (A.translate k x)) ∧ A.penalty x = 0 := by
  classical
  obtain ⟨j, hj, hpj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (A.p_sum ▸ one_ne_zero :
    ∑ i, A.p i ≠ 0)
  have hgj : A.g j = 0 := by
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (A.g_nonneg i) (A.p_nonneg i))).mp A.complementary j hj
    exact (mul_eq_zero.mp hj0).resolve_right hpj
  let k := (∑ i, A.b i).toNat
  let d : ℤ := A.mass k - ∑ i, A.b i
  have hd : 0 ≤ d :=
    sub_nonneg.mpr ((Int.self_le_toNat _).trans (Int.ofNat_le.mpr (A.mass_ge k)))
  let l := fun i => A.b i + if i = j then d else 0
  obtain ⟨x, hx⟩ := A.translate_surjective k l
  refine ⟨x, ⟨k, ?_⟩, ?_⟩
  · rw [hx]
    constructor
    · simp [l, Finset.sum_add_distrib, d]
    · intro i
      exact le_add_of_nonneg_right (by split <;> first | exact hd | exact le_rfl)
  · rw [← A.penalty_translate k, hx]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = j
    · simp [hi, hgj]
    · simp [l, hi]

/-- A finite integer box captures every feasible offset below a given remainder.
The coordinates of the box are bounded before considering the step number. -/
theorem finite_sublevel (B : R) :
    ∃ s : Finset (ι → ℤ), ∀ x, (∃ k, A.feasible k (A.translate k x)) →
      A.D (A.displacement A.r x) ≤ B → x ∈ s := by
  classical
  let c := fun i => (A.r : R) * A.p i
  have hex (i : ι) := exists_nat_gt (|c i| + 3 * B + 1)
  let N := fun i => (hex i).choose
  refine ⟨Fintype.piFinset (fun i => Finset.Icc (-(N i : ℤ)) (N i : ℤ)), ?_⟩
  rintro x ⟨k, hk⟩ hx
  have hxsum := ((A.feasible_translate k x).mp hk).1
  have hsum : ∑ i, A.displacement A.r x i = 0 := by
    simp only [displacement, Finset.sum_sub_distrib, ← Int.cast_sum, hxsum,
      Int.cast_natCast, ← Finset.mul_sum, A.p_sum, mul_one, sub_self]
  have hbound := A.coercive _ hsum
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := (Finset.single_le_sum (f := fun j => A.displacement A.r x j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hbound
  have hN : |c i| + 3 * B + 1 < (N i : R) := (hex i).choose_spec
  change ((x i : R) - c i) ^ 2 ≤ _ at hi
  apply Finset.mem_Icc.mpr
  constructor
  · apply (Int.cast_le (R := R)).mp
    rw [Int.cast_neg, Int.cast_natCast]
    nlinarith only [hi, hx, hN, neg_le_abs (c i), sq_nonneg ((x i : R) - c i + 1 / 2)]
  · apply (Int.cast_le (R := R)).mp
    rw [Int.cast_natCast]
    nlinarith only [hi, hx, hN, le_abs_self (c i), sq_nonneg ((x i : R) - c i - 1 / 2)]

omit [Archimedean R] in
theorem active_bound {k : ℕ} {l : ι → ℤ} (hl : A.feasible k l)
    (hz : A.penalty l = 0) {i : ι} (hi : 0 < A.g i) : l i = A.b i := by
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (A.g_nonneg j)
    (sub_nonneg.mpr (Int.cast_le.mpr (hl.2 j))))).mp hz i (Finset.mem_univ _)
  exact Int.cast_injective (α := R) (sub_eq_zero.mp ((mul_eq_zero.mp hi0).resolve_left hi.ne'))

/-- Exact stabilization of the entire set of optimal lengths along one residue
class. The loss stabilizes at `v`. Every coordinate with positive penalty is
pinned at its lower bound, even when the minimizer is nonunique. -/
theorem eventual_affine :
    ∃ (S : Finset (ι → ℤ)) (v : R) (N : ℕ), S.Nonempty ∧ ∀ k ≥ N,
      (∀ l, A.feasible k l → v ≤ A.loss k l) ∧
      (∀ l, A.optimal k l ↔ ∃ x ∈ S, l = A.translate k x) ∧
      ∀ l, A.optimal k l → A.penalty l = 0 ∧ A.loss k l = v ∧
        ∀ i, 0 < A.g i → l i = A.b i := by
  obtain ⟨S, v, N, hS, h⟩ := eventual_minimizers
    (fun k x => A.feasible k (A.translate k x)) A.penalty
    (fun x => A.D (A.displacement A.r x)) A.mass A.mass_ge
    (fun h hk => A.feasible_mono h hk)
    (fun {k x} hk => by rw [← A.penalty_translate k]; exact A.penalty_nonneg hk)
    A.zero_penalty_competitor A.finite_sublevel
  refine ⟨S, v, N, hS, ?_⟩
  intro k hk
  obtain ⟨hmem, hclose⟩ := h k hk
  have hgood (x) (hx : x ∈ S) : A.feasible k (A.translate k x) ∧
      A.penalty (A.translate k x) = 0 ∧ A.loss k (A.translate k x) = v := by
    obtain ⟨hF, hc, hf⟩ := hmem x hx
    exact ⟨hF, by rw [A.penalty_translate, hc],
      by rw [A.loss_translate, hc, mul_zero, zero_add, hf]⟩
  have hsmall (l) (hl : A.feasible k l) (hle : A.loss k l ≤ v) :
      ∃ x ∈ S, l = A.translate k x := by
    obtain ⟨x, rfl⟩ := A.translate_surjective k l
    rw [A.loss_translate] at hle
    exact ⟨x, hclose x hl hle, rfl⟩
  have hlower (l) (hl : A.feasible k l) : v ≤ A.loss k l := by
    by_contra! hlt
    obtain ⟨x, hx, rfl⟩ := hsmall l hl hlt.le
    exact hlt.ne (hgood x hx).2.2
  have hopt (l) : A.optimal k l ↔ ∃ x ∈ S, l = A.translate k x := by
    constructor
    · intro hl
      obtain ⟨a, ha⟩ := hS
      obtain ⟨hF, _, heq⟩ := hgood a ha
      exact hsmall l hl.1 ((hl.2 _ hF).trans_eq heq)
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hF, _, heq⟩ := hgood x hx
      exact ⟨hF, fun l' hl' => heq.le.trans (hlower l' hl')⟩
  refine ⟨hlower, hopt, ?_⟩
  intro l hl
  obtain ⟨x, hx, rfl⟩ := (hopt l).mp hl
  obtain ⟨hF, hz, heq⟩ := hgood x hx
  exact ⟨hz, heq, fun _ => A.active_bound hF hz⟩

end Ray

section Quadratic

variable {K : Type*} [Field K] [LinearOrder K]

def dot (x y : ι → K) : K := ∑ i, x i * y i

def action (H : ι → ι → K) (x : ι → K) (i : ι) : K := ∑ j, H i j * x j

def form (H : ι → ι → K) (x : ι → K) : K := dot x (action H x)

def gap (H : ι → ι → K) (p : ι → K) (i : ι) : K :=
  2 * (form H p - action H p i)

def simplex (x : ι → K) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

def liftInt (l : ι → ℤ) (i : ι) : K := l i

variable {H : ι → ι → K} {p : ι → K}

omit [LinearOrder K] in
theorem dot_symmetry (hsymm : ∀ i j, H i j = H j i) (x y : ι → K) :
    dot x (action H y) = dot y (action H x) := by
  unfold dot action
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hsymm j i]
  ring

omit [LinearOrder K] in
theorem form_expand (hsymm : ∀ i j, H i j = H j i) (x y : ι → K) (t : K) :
    form H (fun i => x i + t * y i) =
      form H x + 2 * t * dot y (action H x) + t ^ 2 * form H y := by
  have hap (i : ι) : action H (fun j => x j + t * y j) i =
      action H x i + t * action H y i := by
    unfold action
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  calc
    _ = form H x + t * dot x (action H y) + t * dot y (action H x) + t ^ 2 * form H y := by
      unfold form dot
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hap]
      ring
    _ = _ := by rw [dot_symmetry hsymm x y]; ring

omit [LinearOrder K] in
theorem gap_dot (H : ι → ι → K) (p x : ι → K) :
    dot (gap H p) x = 2 * (form H p * (∑ i, x i) - dot x (action H p)) := by
  unfold dot gap
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem gap_complementary (H : ι → ι → K) (hp : simplex p) :
    dot (gap H p) p = 0 := by
  rw [gap_dot, hp.2, mul_one, form, sub_self, mul_zero]

variable [IsStrictOrderedRing K]

private theorem positive_step {a d : K} (ha : 0 < a) :
    ∃ t : K, 0 < t ∧ t ≤ 1 ∧ 0 < 2 * t * a + t ^ 2 * d := by
  have hden : 0 < a + |d| := add_pos_of_pos_of_nonneg ha (abs_nonneg _)
  let t := a / (a + |d|)
  have ht : 0 < t := div_pos ha hden
  have hta : t * (a + |d|) = a := div_mul_cancel₀ _ hden.ne'
  have htd : 0 < 2 * a + t * d := by
    nlinarith only [hta, ha, mul_pos ht ha, mul_le_mul_of_nonneg_left (neg_le_abs d) ht.le]
  refine ⟨t, ht, (div_le_one hden).mpr (le_add_of_nonneg_right (abs_nonneg _)), ?_⟩
  nlinarith only [mul_pos ht htd]

/-- A direct one-sided perturbation toward the i-th simplex vertex. -/
theorem gap_nonneg (hsymm : ∀ i j, H i j = H j i) (hp : simplex p)
    (hmax : ∀ x, simplex x → form H x ≤ form H p) (i : ι) : 0 ≤ gap H p i := by
  classical
  have hle : action H p i ≤ form H p := by
    by_contra! hgt
    let e : ι → K := fun j => if j = i then 1 else 0
    let y := fun j => e j - p j
    have hy : ∑ j, y j = 0 := by simp [y, e, Finset.sum_sub_distrib, hp.2]
    have hdot : dot y (action H p) = action H p i - form H p := by
      simp [y, e, dot, form, sub_mul, Finset.sum_sub_distrib, ite_mul]
    obtain ⟨t, ht, ht1, hinc⟩ := positive_step (d := form H y) (sub_pos.mpr hgt)
    have hs : simplex (fun j => p j + t * y j) := by
      constructor
      · intro j
        have he : 0 ≤ e j := by unfold e; split <;> simp
        calc
          _ = (1 - t) * p j + t * e j := by unfold y; ring
          _ ≥ 0 := add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hp.1 j)) (mul_nonneg ht.le he)
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hy, hp.2, mul_zero, add_zero]
    have hle' := hmax _ hs
    rw [form_expand hsymm, hdot] at hle'
    linarith only [hle', hinc]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr hle)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem form_centered (hsymm : ∀ i j, H i j = H j i) (p x : ι → K) (m : K)
    (hx : ∑ i, x i = m) :
    form H x = m ^ 2 * form H p - m * dot (gap H p) x +
      form H (fun i => x i - m * p i) := by
  let y := fun i => x i - m * p i
  have he := form_expand hsymm y p m
  have heq : (fun i => y i + m * p i) = x := funext fun _ => sub_add_cancel _ _
  have hd : dot y (action H p) = dot x (action H p) - m * form H p := by
    unfold form dot
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold y; ring
  rw [heq, dot_symmetry hsymm p y, hd] at he
  rw [gap_dot, hx, he]
  unfold y
  ring

/-- The part of the quadratic value independent of the chosen lengths. -/
def baseline (H : ι → ι → K) (p : ι → K) (b : ι → ℤ) (m : ℕ) : K :=
  (m : K) ^ 2 * form H p - m * dot (gap H p) (liftInt b)

omit [IsStrictOrderedRing K] in
theorem Ray.value (A : Ray ι K) (hsymm : ∀ i j, H i j = H j i)
    (hg : A.g = gap H A.p) (hD : A.D = fun y => -form H y)
    {k : ℕ} {l : ι → ℤ} (hl : A.feasible k l) :
    form H (liftInt l) = baseline H A.p A.b (A.mass k) - A.loss k l := by
  have hsum : ∑ i, (liftInt l i : K) = A.mass k := by
    rw [show (∑ i, (liftInt l i : K)) = ((∑ i, l i : ℤ) : K) from (Int.cast_sum _ _).symm,
      hl.1, Int.cast_natCast]
  have hpen : A.penalty l = dot (gap H A.p) (liftInt l) - dot (gap H A.p) (liftInt A.b) := by
    unfold Ray.penalty dot liftInt
    simp_rw [hg, mul_sub, Finset.sum_sub_distrib]
  rw [form_centered hsymm A.p _ _ hsum, baseline, Ray.loss, hpen, hD]
  unfold Ray.displacement liftInt
  ring

def admissible (b : ι → ℤ) (m : ℕ) (l : ι → ℤ) : Prop :=
  ∑ i, l i = (m : ℤ) ∧ ∀ i, b i ≤ l i

def maximizes (H : ι → ι → K) (b : ι → ℤ) (m : ℕ) (l : ι → ℤ) : Prop :=
  admissible b m l ∧ ∀ l', admissible b m l' → form H (liftInt l') ≤ form H (liftInt l)

theorem Ray.maximizes_iff (A : Ray ι K) (hsymm : ∀ i j, H i j = H j i)
    (hg : A.g = gap H A.p) (hD : A.D = fun y => -form H y) (k : ℕ) (l : ι → ℤ) :
    maximizes H A.b (A.mass k) l ↔ A.optimal k l := by
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, ?_⟩
    intro l' hl'
    have hle := h l' hl'
    rw [A.value hsymm hg hD hl', A.value hsymm hg hD (k := k) hl] at hle
    exact (sub_le_sub_iff_left _).mp hle
  · rintro ⟨hl, h⟩
    refine ⟨hl, ?_⟩
    intro l' hl'
    rw [A.value hsymm hg hD (k := k) hl', A.value hsymm hg hD hl]
    exact sub_le_sub_left (h l' hl') _

/-- The full optimizer family for a symmetric quadratic form on the integer
simplex with coordinate lower bounds. The hypotheses refer only to the
continuous problem, a denominator of its solution and the zero-sum bound.

The maximum is `baseline H p b (r + k * L) - v`. In particular, within the
residue class both the constant correction and the finite list of intercepts
are independent of `k`. No strict complementarity assumption is used. -/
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
        ∀ i, 0 < gap H p i → l i = b i := by
  let A : Ray ι K := {
    r, L, b, p, q, g := gap H p, D := fun y => -form H y
    period_pos := hL
    p_nonneg := hp.1
    p_sum := hp.2
    integral := hq
    g_nonneg := gap_nonneg hsymm hp hmax
    complementary := gap_complementary H hp
    coercive := hcurv }
  obtain ⟨S, v, N, hS, h⟩ := A.eventual_affine
  refine ⟨S, v, N, hS, ?_⟩
  intro k hk
  obtain ⟨hlower, hopt, hval⟩ := h k hk
  have equivalence := A.maximizes_iff hsymm rfl rfl k
  refine ⟨?_, fun l => (equivalence l).trans (hopt l), ?_⟩
  · intro l hl
    exact (A.value hsymm rfl rfl (k := k) hl).le.trans (sub_le_sub_left (hlower l hl) _)
  · intro l hl
    have hl' := (equivalence l).mp hl
    obtain ⟨_, heq, hpinned⟩ := hval l hl'
    exact ⟨(A.value hsymm rfl rfl hl'.1).trans (congrArg (_ - ·) heq), hpinned⟩

end Quadratic


end Kemeny.Offsets
end OffsetsSource

noncomputable section DoublingSource
/-!
# The quadratic form on undirected edge lengths

A length on an edge is repeated on its two oriented darts. Summing the four
entries in each block of the Poisson matrix gives the interaction term, and
symmetrization leaves the quadratic value unchanged.
-/


namespace Kemeny.Doubling

open FirstHit Offsets

variable {ι V : Type*} [Fintype ι]

abbrev Dart (ι : Type*) := ι × Bool

def duplicate (x : ι → ℝ) (d : Dart ι) : ℝ := x d.1

theorem sum_duplicate (x : ι → ℝ) :
    ∑ d, duplicate x d = 2 * ∑ i, x i := by
  rw [Fintype.sum_prod_type]
  simp only [duplicate, Fintype.sum_bool, Finset.sum_add_distrib, two_mul]

theorem sum_sq_duplicate (x : ι → ℝ) :
    ∑ d, duplicate x d ^ 2 = 2 * ∑ i, x i ^ 2 :=
  sum_duplicate (fun i => x i ^ 2)

variable (F : Dart ι → Dart ι → ℝ)

def diagonal (i : ι) : ℝ := ∑ a : Bool, F (i, a) (i, a)

def block (i j : ι) : ℝ := ∑ a : Bool, ∑ c : Bool, F (i, a) (j, c)

theorem diagonal_duplicate (x : ι → ℝ) :
    ∑ d, F d d * duplicate x d = ∑ i, diagonal F i * x i := by
  rw [Fintype.sum_prod_type]
  simp only [duplicate, diagonal, Finset.sum_mul]

theorem block_duplicate (x : ι → ℝ) :
    ∑ d, duplicate x d * act F (duplicate x) d = ∑ i, x i * ∑ j, block F i j * x j := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [duplicate, act, Fintype.sum_prod_type, block, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

variable [DecidableEq ι]

def raw (i j : ι) : ℝ :=
  2 * diagonal F i - block F i j + if i = j then 1 else 0

/-- Symmetric matrix on undirected edges. No reversibility of F is assumed. -/
def H (i j : ι) : ℝ := (raw F i j + raw F j i) / 2

omit [Fintype ι] in
theorem symmetric (i j : ι) : H F i j = H F j i := by
  rw [H, H, add_comm]

theorem form_symmetric (x : ι → ℝ) : form (H F) x = form (raw F) x := by
  have htr : (∑ i, ∑ j, x i * (raw F j i * x j)) = form (raw F) x := by
    rw [Finset.sum_comm]
    unfold form dot action
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  calc
    _ = (form (raw F) x + ∑ i, ∑ j, x i * (raw F j i * x j)) / 2 := by
      unfold form dot action
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold H
      ring
    _ = _ := by rw [htr]; ring

theorem form_raw (x : ι → ℝ) :
    form (raw F) x =
      (2 * ∑ i, x i) * (∑ i, diagonal F i * x i) -
      (∑ i, x i * ∑ j, block F i j * x j) + ∑ i, x i ^ 2 := by
  have ha (i : ι) : action (raw F) x i =
      2 * diagonal F i * (∑ j, x j) - (∑ j, block F i j * x j) + x i := by
    simp [action, raw, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ite_mul, Finset.mul_sum]
  unfold form dot
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha]
  ring

/-- This identity also holds on real signed displacements. -/
theorem form_duplicate (x : ι → ℝ) :
    form (H F) x =
      (∑ d, duplicate x d) * (∑ d, F d d * duplicate x d) -
      (∑ d, duplicate x d * act F (duplicate x) d) + (1 / 2) * ∑ d, duplicate x d ^ 2 := by
  rw [form_symmetric, form_raw, diagonal_duplicate, sum_duplicate, sum_sq_duplicate,
    block_duplicate]
  ring

variable {F} {E : Expansion (Dart ι)}

omit [DecidableEq ι] in
theorem expansion_total {x : ι → ℝ} (hx : ∀ d, (E.x d : ℝ) = duplicate x d) :
    E.total = 2 * ∑ i, x i := by
  unfold Expansion.total
  simp_rw [hx, sum_duplicate]

/-- The expanded Markov chain has exactly the quadratic value of H. -/
theorem expansion_quadratic {x : ι → ℝ} (hx : ∀ d, (E.x d : ℝ) = duplicate x d) :
    E.quadratic F = form (H F) x := by
  rw [form_duplicate]
  unfold Expansion.quadratic Expansion.total
  simp_rw [hx]
  have hact (d : Dart ι) : ∑ e, duplicate x d * F d e * duplicate x e =
      duplicate x d * act F (duplicate x) d := by
    simp only [act, Finset.mul_sum, mul_assoc]
  simp_rw [hact]

theorem kemeny_form (hP : E.Poisson F) {x : ι → ℝ}
    (hx : ∀ d, (E.x d : ℝ) = duplicate x d) (s : E.State) :
    (2 * ∑ i, x i) * (E.kemeny s + 1 / 2) = form (H F) x := by
  rw [← expansion_total hx, hP.kemeny_formula, expansion_quadratic hx]

variable [DecidableEq V] {G : DartGraph (Dart ι) V}

/-- Reversal preserves the edge, and the two transition operators agree. -/
structure Compatible (G : DartGraph (Dart ι) V) (E : Expansion (Dart ι)) : Prop where
  min_three : G.MinThree
  rev : ∀ d, (G.rev d).1 = d.1
  transition : ∀ u d, G.transition u d = act E.P u d

namespace Compatible

variable (hc : Compatible G E) (hP : E.Poisson F)
include hc hP

theorem residual {y : ι → ℝ} (hy : ∑ i, y i = 0) (d : Dart ι) :
    duplicate y d = act F (duplicate y) d - G.transition (act F (duplicate y)) d := by
  rw [hc.transition]
  exact (hP _ (by rw [sum_duplicate, hy, mul_zero]) d).symm

omit hc hP [DecidableEq V] in
theorem form_zero_sum (F : Dart ι → Dart ι → ℝ) {y : ι → ℝ} (hy : ∑ i, y i = 0) :
    -form (H F) y =
      (∑ d, duplicate y d * act F (duplicate y) d) - (1 / 2) * ∑ d, duplicate y d ^ 2 := by
  rw [form_duplicate, sum_duplicate, hy]
  ring

/-- The normalization is in undirected edge coordinates, as required by
the integer optimization theorems. -/
theorem curvature (y : ι → ℝ) (hy : ∑ i, y i = 0) :
    ∑ i, y i ^ 2 ≤ 3 * (-form (H F) y) := by
  have hrev (d) : duplicate y (G.rev d) = duplicate y d := by rw [duplicate, hc.rev]; rfl
  have he := G.energy_lower_bound hc.min_three (hc.residual hP hy) hrev
  rw [form_zero_sum F hy]
  linarith only [he, sum_sq_duplicate y]

/-- Equality occurs precisely for a balanced displacement supported on
edges whose two end vertices both have degree three. -/
theorem curvature_eq_iff (y : ι → ℝ) (hy : ∑ i, y i = 0) :
    ∑ i, y i ^ 2 = 3 * (-form (H F) y) ↔
      (∀ v, ∑ d ∈ G.outgoing v, duplicate y d = 0) ∧
      (∀ d, duplicate y d ≠ 0 → G.degree (G.tail d) = 3) := by
  have hrev (d) : duplicate y (G.rev d) = duplicate y d := by rw [duplicate, hc.rev]; rfl
  rw [← G.energy_eq_iff hc.min_three (hc.residual hP hy) hrev, form_zero_sum F hy]
  constructor <;> intro h <;> linarith only [h, sum_sq_duplicate y]

end Compatible

section Optimization

variable {b l l' : ι → ℤ} {m : ℕ} (hb : ∀ i, 0 < b i)

/-- Keep the same base transition matrix and use both copies of the
new positive integer edge lengths. -/
def stretch (E : Expansion (Dart ι)) (hb : ∀ i, 0 < b i) (hl : admissible b m l) :
    Expansion (Dart ι) where
  P := E.P
  x d := (l d.1).toNat
  pos d := Int.pos_iff_toNat_pos.mp ((hb d.1).trans_le (hl.2 d.1))
  nonneg := E.nonneg
  row := E.row
  col := E.col

omit [DecidableEq ι] in
theorem stretch_lengths (E : Expansion (Dart ι)) (hl : admissible b m l) (d : Dart ι) :
    ((stretch E hb hl).x d : ℝ) = duplicate (liftInt l) d := by
  change ((l d.1).toNat : ℝ) = l d.1
  rw [← Int.cast_natCast, Int.toNat_of_nonneg ((hb d.1).le.trans (hl.2 d.1))]

omit [DecidableEq ι] in
theorem stretch_total (E : Expansion (Dart ι)) (hl : admissible b m l) :
    (stretch E hb hl).total = 2 * (m : ℝ) := by
  rw [expansion_total (stretch_lengths hb E hl)]
  unfold liftInt
  rw [← Int.cast_sum, hl.1, Int.cast_natCast]

theorem stretch_value (hP : E.Poisson F) (hl : admissible b m l)
    (s : (stretch E hb hl).State) :
    2 * (m : ℝ) * ((stretch E hb hl).kemeny s + 1 / 2) = form (H F) (liftInt l) := by
  have hp : (stretch E hb hl).Poisson F := hP
  rw [← stretch_total hb E hl, hp.kemeny_formula, expansion_quadratic (stretch_lengths hb E hl)]

theorem stretch_le_iff (hP : E.Poisson F) (hl : admissible b m l) (hl' : admissible b m l')
    (s : (stretch E hb hl).State) (s' : (stretch E hb hl').State) :
    (stretch E hb hl).kemeny s ≤ (stretch E hb hl').kemeny s' ↔
      form (H F) (liftInt l) ≤ form (H F) (liftInt l') := by
  have hm : 0 < 2 * (m : ℝ) := (stretch E hb hl).total_pos s.1 |>.trans_eq (stretch_total hb E hl)
  rw [← stretch_value hb hP hl s, ← stretch_value hb hP hl' s',
    mul_le_mul_iff_right₀ hm, add_le_add_iff_right]

/-- The comparison quantifies over all initial states of both expanded
chains. A length vector is required to be admissible. -/
def maximizesKemeny (E : Expansion (Dart ι)) (hb : ∀ i, 0 < b i) (m : ℕ) (l : ι → ℤ) : Prop :=
  ∃ hl : admissible b m l, ∀ (s : (stretch E hb hl).State)
    (l' : ι → ℤ) (hl' : admissible b m l') (s' : (stretch E hb hl').State),
    (stretch E hb hl').kemeny s' ≤ (stretch E hb hl).kemeny s

theorem maximizesKemeny_iff [Nonempty ι] (hP : E.Poisson F) :
    maximizesKemeny E hb m l ↔ maximizes (H F) b m l := by
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, ?_⟩
    intro l' hl'
    let d : Dart ι := (Classical.arbitrary ι, false)
    let s := (stretch E hb hl).start d
    let s' := (stretch E hb hl').start d
    exact (stretch_le_iff hb hP hl' hl s' s).mp (h s l' hl' s')
  · rintro ⟨hl, h⟩
    exact ⟨hl, fun s l' hl' s' => (stretch_le_iff hb hP hl' hl s' s).mpr (h l' hl')⟩

/-- All maximizing length vectors for the expanded Kemeny constant on
one progression. The hypothesis on p concerns only the continuous quadratic
problem. Every equality here is uniform in the initial state. -/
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
        ∀ i, 0 < gap (H F) p i → l i = b i := by
  obtain ⟨S, v, N, hS, h⟩ := eventual_quadratic (H F) b r L p q
    (symmetric F) (hc.curvature hP) hp hmax hL hq
  refine ⟨S, v, N, hS, ?_⟩
  intro k hk
  obtain ⟨hbound, hopt, hvalue⟩ := h k hk
  refine ⟨fun l => (maximizesKemeny_iff hb hP).trans (hopt l), ?_, ?_⟩
  · intro l hl s
    exact (stretch_value hb hP hl s).le.trans (hbound l hl)
  · intro l hl hbest
    obtain ⟨heq, hpin⟩ := hvalue l ((maximizesKemeny_iff hb hP).mp hbest)
    exact ⟨fun s => (stretch_value hb hP hl s).trans heq, hpin⟩

end Optimization


end Kemeny.Doubling
end DoublingSource

noncomputable section SupportSource
/-!
# A simplex optimum over the coefficient field

Projection onto zero-sum directions is constructed one coordinate at a time.
If the stationary point of a face is infeasible, moving toward it up to the
first boundary coordinate improves the value weakly. No compactness is used.
-/

namespace Kemeny.Support

open Offsets

variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {H : ι → ι → K}

def Supported (s : Finset ι) (x : ι → K) : Prop := ∀ i, i ∉ s → x i = 0

def Tangent (s : Finset ι) (x : ι → K) : Prop := Supported s x ∧ ∑ i, x i = 0

def cross (H : ι → ι → K) (x y : ι → K) : K := dot x (action H y)

def Curved (H : ι → ι → K) : Prop :=
  ∀ y, ∑ i, y i = 0 → ∑ i, y i ^ 2 ≤ 3 * (-form H y)

theorem neg_form (hc : Curved H) {x : ι → K} (hs : ∑ i, x i = 0) (hne : x ≠ 0) :
    form H x < 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hp : 0 < ∑ i, x i ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  linarith only [hc x hs, hp]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cross_add (H : ι → ι → K) (x y z : ι → K) (a : K) :
    cross H (fun i => x i + a * y i) z = cross H x z + a * cross H y z := by
  unfold cross dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cross_add_right (hs : ∀ i j, H i j = H j i) (x y z : ι → K) (a : K) :
    cross H x (fun i => y i + a * z i) = cross H x y + a * cross H x z := by
  have h (u v : ι → K) : cross H u v = cross H v u := dot_symmetry hs u v
  rw [h x, cross_add, h y, h z]

theorem project (hs : ∀ i j, H i j = H j i) (hc : Curved H) (s : Finset ι) (x : ι → K) :
    ∃ p, (∑ i, p i) = ∑ i, x i ∧ (∀ i, i ∉ s → p i = x i) ∧
      ∀ d, Tangent s d → cross H d p = 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    refine ⟨x, rfl, fun _ _ => rfl, ?_⟩
    intro d hd
    have he : d = 0 := funext fun i => hd.1 i (by simp)
    simp [he, cross, dot]
  | @insert a s ha ih =>
    obtain ⟨p, hp, hpx, hstat⟩ := ih x
    by_cases hex : ∃ u : ι → K, Tangent (insert a s) u ∧ u a ≠ 0
    · obtain ⟨u, hu, hua⟩ := hex
      obtain ⟨v, hv, hvu, hstatv⟩ := ih u
      have hva : v a ≠ 0 := (hvu a ha).trans_ne hua
      have hv0 := hv.trans hu.2
      have hvv : cross H v v ≠ 0 :=
        (neg_form hc hv0 (fun h => hva (congrFun h a))).ne
      let c := -(cross H v p) / cross H v v
      let q := fun i => p i + c * v i
      have hvq : cross H v q = 0 := by
        unfold q
        rw [cross_add_right hs]
        unfold c
        rw [div_mul_cancel₀ _ hvv, add_neg_cancel]
      refine ⟨q, ?_, ?_, ?_⟩
      · simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum, hv0, hp, mul_zero, add_zero]
      · intro i hi
        have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
        simp [q, hpx i his, hvu i his, hu.1 i hi]
      · intro d hd
        let t := -(d a) / v a
        let w := fun i => d i + t * v i
        have hw : Tangent s w := by
          constructor
          · intro i hi
            by_cases hia : i = a
            · subst i
              unfold w t
              rw [div_mul_cancel₀ _ hva, add_neg_cancel]
            · have hmem : i ∉ insert a s := by simp [hia, hi]
              simp [w, hd.1 i hmem, hvu i hi, hu.1 i hmem]
          · simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hd.2, hv0, mul_zero, add_zero]
        have hwq : cross H w q = 0 := by
          unfold q
          rw [cross_add_right hs, hstat w hw, hstatv w hw, mul_zero, add_zero]
        unfold w at hwq
        rwa [cross_add, hvq, mul_zero, add_zero] at hwq
    · refine ⟨p, hp, fun i hi => hpx i (fun h => hi (Finset.mem_insert_of_mem h)), ?_⟩
      intro d hd
      refine hstat d ⟨?_, hd.2⟩
      intro i hi
      by_cases hia : i = a
      · subst i
        exact Classical.byContradiction fun h => hex ⟨d, hd, h⟩
      · exact hd.1 i (by simp [hia, hi])

theorem step_value (hs : ∀ i j, H i j = H j i) (hc : Curved H)
    {s : Finset ι} {p x : ι → K} (hp : ∑ i, p i = 1) (hps : Supported s p)
    (hstat : ∀ d, Tangent s d → cross H d p = 0)
    (hx : simplex x) (hxs : Supported s x) {t : K} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    form H x ≤ form H (fun i => p i + t * (x i - p i)) := by
  let d := fun i => x i - p i
  have hd : Tangent s d := by
    constructor
    · intro i hi
      simp [d, hxs i hi, hps i hi]
    · simp only [d, Finset.sum_sub_distrib, hx.2, hp, sub_self]
  have he : dot d (action H p) = 0 := hstat d hd
  have hle : form H d ≤ 0 := by
    linarith only [hc d hd.2, Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (d i))]
  have hx' := form_expand hs p d 1
  have hxe : (fun i => p i + 1 * d i) = x := by funext i; unfold d; ring
  rw [hxe, he] at hx'
  have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht, ht']
  change _ ≤ form H (fun i => p i + t * d i)
  rw [form_expand hs, he]
  linarith only [hx', mul_le_mul_of_nonpos_right ht2 hle]

/-- Cut the segment from the stationary point to the feasible point where
its last negative coordinate first reaches zero. -/
theorem boundary (hs : ∀ i j, H i j = H j i) (hc : Curved H)
    {s : Finset ι} {p x : ι → K} (hp : ∑ i, p i = 1) (hps : Supported s p)
    (hstat : ∀ d, Tangent s d → cross H d p = 0)
    (hx : simplex x) (hxs : Supported s x) (hneg : ¬∀ i, 0 ≤ p i) :
    ∃ (s' : Finset ι) (y : ι → K), s' ⊂ s ∧ simplex y ∧ Supported s' y ∧ form H x ≤ form H y := by
  classical
  let u := Finset.univ.filter fun i => p i < 0
  have hu : u.Nonempty := by
    by_contra hn
    exact hneg fun i => le_of_not_gt fun hi => hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let f := fun i => -p i / (x i - p i)
  obtain ⟨a, ha, hmax⟩ := u.exists_max_image f hu
  have hpa := (Finset.mem_filter.mp ha).2
  have hxa : 0 < x a - p a := sub_pos.mpr (hpa.trans_le (hx.1 a))
  have ha' : a ∈ s := by
    by_contra hn
    exact hpa.ne (hps a hn)
  have h0 : 0 ≤ f a := div_nonneg (neg_nonneg.mpr hpa.le) hxa.le
  have h1 : f a ≤ 1 := (div_le_one hxa).mpr (by linarith only [hx.1 a])
  let y := fun i => p i + f a * (x i - p i)
  refine ⟨s.erase a, y, Finset.erase_ssubset ha', ⟨?_, ?_⟩, ?_,
    step_value hs hc hp hps hstat hx hxs h0 h1⟩
  · intro i
    unfold y
    by_cases hi : p i < 0
    · have hxi : 0 < x i - p i := sub_pos.mpr (hi.trans_le (hx.1 i))
      have hi' : -p i ≤ f a * (x i - p i) :=
        (div_le_iff₀ hxi).mp (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      linarith only [hi']
    · have hp' := le_of_not_gt hi
      nlinarith only [mul_nonneg (sub_nonneg.mpr h1) hp', mul_nonneg h0 (hx.1 i)]
  · simp only [y, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hp, hx.2, sub_self, mul_zero, add_zero]
  · intro i hi
    by_cases he : i = a
    · subst i
      unfold y f
      rw [div_mul_cancel₀ _ hxa.ne', add_neg_cancel]
    · have his : i ∉ s := fun h => hi (Finset.mem_erase.mpr ⟨he, h⟩)
      simp [y, hps i his, hxs i his]

/-- Existence over any ordered coefficient field, including the rationals. -/
theorem exists_maximum [Nonempty ι] (hs : ∀ i j, H i j = H j i) (hc : Curved H) :
    ∃ p, simplex p ∧ ∀ x, simplex x → form H x ≤ form H p := by
  classical
  have hproj (s : Finset ι) : ∃ p : ι → K,
      (∃ x : ι → K, simplex x ∧ Supported s x) →
      (∑ i, p i = 1) ∧ Supported s p ∧ ∀ d, Tangent s d → cross H d p = 0 := by
    by_cases h : ∃ x : ι → K, simplex x ∧ Supported s x
    · obtain ⟨x, hx, hxs⟩ := h
      obtain ⟨p, hp, hpx, hstat⟩ := project hs hc s x
      exact ⟨p, fun _ => ⟨hp.trans hx.2, fun i hi => (hpx i hi).trans (hxs i hi), hstat⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  let p := fun s => (hproj s).choose
  let good := Finset.univ.filter fun s => simplex (p s)
  have dominate (s : Finset ι) (x : ι → K) (hx : simplex x) (hxs : Supported s x) :
      ∃ t ∈ good, form H x ≤ form H (p t) := by
    induction s using Finset.strongInductionOn generalizing x with
    | _ s ih =>
      obtain ⟨hp, hps, hstat⟩ := (hproj s).choose_spec ⟨x, hx, hxs⟩
      by_cases h : ∀ i, 0 ≤ p s i
      · refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hp⟩, ?_⟩
        simpa only [zero_mul, add_zero] using
          step_value hs hc hp hps hstat hx hxs (le_refl 0) zero_le_one
      · obtain ⟨t, y, hts, hy, hys, hle⟩ := boundary hs hc hp hps hstat hx hxs h
        obtain ⟨u, hu, h⟩ := ih t hts y hy hys
        exact ⟨u, hu, hle.trans h⟩
  let a := Classical.arbitrary ι
  let e : ι → K := fun i => if i = a then 1 else 0
  have he : simplex e := by
    constructor
    · intro i; unfold e; split <;> simp
    · simp [e]
  obtain ⟨u, hu, _⟩ := dominate Finset.univ e he (by simp [Supported])
  obtain ⟨s, hsg, hmax⟩ := good.exists_max_image (fun t => form H (p t)) ⟨u, hu⟩
  refine ⟨p s, (Finset.mem_filter.mp hsg).2, ?_⟩
  intro x hx
  obtain ⟨t, ht, hle⟩ := dominate Finset.univ x hx (by simp [Supported])
  exact hle.trans (hmax t ht)

/-- A nonnegative gradient gap is a sufficient certificate for the unique
maximum. The estimate includes the explicit squared-distance penalty. -/
theorem certificate (hs : ∀ i j, H i j = H j i) (hc : Curved H)
    {p : ι → K} (hp : simplex p) (hg : ∀ i, 0 ≤ gap H p i)
    (x : ι → K) (hx : simplex x) :
    (∑ i, (x i - p i) ^ 2) ≤ 3 * (form H p - form H x) := by
  have he := form_centered hs p x 1 hx.2
  simp only [one_pow, one_mul] at he
  have hle : 0 ≤ dot (gap H p) x :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hg i) (hx.1 i)
  have hsum : ∑ i, (x i - p i) = 0 := by rw [Finset.sum_sub_distrib, hx.2, hp.2, sub_self]
  linarith only [he, hle, hc _ hsum]

theorem unique_maximum (hs : ∀ i j, H i j = H j i) (hc : Curved H)
    {p : ι → K} (hp : simplex p) (hg : ∀ i, 0 ≤ gap H p i)
    (x : ι → K) (hx : simplex x) : form H x ≤ form H p ∧ (form H x = form H p → x = p) := by
  have he := certificate hs hc hp hg x hx
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (x i - p i))
  refine ⟨by linarith only [he, hn], ?_⟩
  intro heq
  have hz : ∑ i, (x i - p i) ^ 2 = 0 := by linarith only [he, hn, heq]
  funext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (x j - p j))).mp hz i (Finset.mem_univ _)))

/-- A concrete (not necessarily minimal) common denominator. -/
def denominator (p : ι → ℚ) : ℕ := ∏ i, (p i).den

theorem denominator_pos (p : ι → ℚ) : 0 < denominator p :=
  Finset.prod_pos fun _ _ => Rat.den_pos _

theorem clear_denominators (p : ι → ℚ) :
    ∃ q : ι → ℤ, ∀ i, (q i : ℚ) = denominator p * p i := by
  have h (i : ι) : ∃ a : ℤ, (a : ℚ) = denominator p * p i := by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j => (p j).den) (Finset.mem_univ i)
    have hd : denominator p = (p i).den * k := hk
    have hne : ((p i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos _).ne'
    have hm : ((p i).den : ℚ) * p i = (p i).num :=
      (congrArg (((p i).den : ℚ) * ·) (Rat.num_div_den (p i)).symm).trans (mul_div_cancel₀ _ hne)
    refine ⟨(k : ℤ) * (p i).num, ?_⟩
    rw [hd, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_comm ((p i).den : ℚ),
      mul_assoc, hm]
  exact ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩

def extend (A : ι → ι → ℚ) (i j : ι) : K := A i j

def liftRat (p : ι → ℚ) (i : ι) : K := p i

theorem cast_sum (p : ι → ℚ) : ((∑ i, p i : ℚ) : K) = ∑ i, liftRat p i :=
  map_sum (Rat.castHom K) p Finset.univ

theorem cast_action (A : ι → ι → ℚ) (p : ι → ℚ) (i : ι) :
    ((action A p i : ℚ) : K) = action (extend A) (liftRat p) i := by
  rw [action, cast_sum]
  simp only [action, liftRat, extend, Rat.cast_mul]

theorem cast_form (A : ι → ι → ℚ) (p : ι → ℚ) :
    ((form A p : ℚ) : K) = form (extend A) (liftRat p) := by
  unfold form dot
  rw [cast_sum]
  simp only [liftRat, Rat.cast_mul, cast_action]

theorem cast_gap (A : ι → ι → ℚ) (p : ι → ℚ) (i : ι) :
    ((gap A p i : ℚ) : K) = gap (extend A) (liftRat p) i := by
  unfold gap
  rw [Rat.cast_mul, Rat.cast_sub, cast_form, cast_action]
  norm_num

theorem restrict_curvature {A : ι → ι → ℚ} (hc : Curved (extend (K := K) A)) : Curved A := by
  intro y hy
  have hsum : ∑ i, (liftRat y i : K) = 0 := by rw [← cast_sum, hy, Rat.cast_zero]
  have he := hc _ hsum
  apply (Rat.cast_le (K := K)).mp
  rw [cast_sum, Rat.cast_mul, Rat.cast_neg, cast_form]
  simpa only [liftRat, pow_two, Rat.cast_mul, show ((3 : ℚ) : K) = 3 by norm_num] using he

/-- A rational coefficient matrix with the curvature bound in K has a
unique simplex optimum in K, with rational coordinates and an explicit
integral step. The inequalities over K follow from the rational gradient
certificate and hold for every point of the larger simplex. -/
theorem rational_maximum [Nonempty ι] (A : ι → ι → ℚ) (hA : ∀ i j, H i j = A i j)
    (hs : ∀ i j, H i j = H j i) (hc : Curved H) :
    ∃ (p : ι → ℚ) (q : ι → ℤ), simplex (liftRat (K := K) p) ∧
      (∀ x, simplex x → form H x ≤ form H (liftRat p)) ∧
      (∀ x, simplex x → form H x = form H (liftRat p) → x = liftRat p) ∧
      0 < denominator p ∧ ∀ i, (q i : K) = denominator p * liftRat p i := by
  have hH : H = extend A := funext fun i => funext (hA i)
  have hsQ (i j : ι) : A i j = A j i := by
    apply Rat.cast_injective (α := K)
    rw [← hA, ← hA, hs]
  have hcQ : Curved A := restrict_curvature (K := K) (A := A) (hH ▸ hc)
  obtain ⟨p, hp, hmax⟩ := exists_maximum hsQ hcQ
  obtain ⟨q, hq⟩ := clear_denominators p
  have hp' : simplex (liftRat (K := K) p) := by
    refine ⟨fun i => Rat.cast_nonneg.mpr (hp.1 i), ?_⟩
    rw [← cast_sum, hp.2, Rat.cast_one]
  have hg (i) : 0 ≤ gap H (liftRat p) i := by
    rw [hH, ← cast_gap]
    exact Rat.cast_nonneg.mpr (gap_nonneg hsQ hp hmax i)
  have hu := unique_maximum hs hc hp' hg
  refine ⟨p, q, hp', fun x hx => (hu x hx).1, fun x hx => (hu x hx).2, denominator_pos p, ?_⟩
  intro i
  have hi := congrArg (fun a : ℚ => (a : K)) (hq i)
  simpa only [liftRat, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using hi

theorem cast_integer_value (A : ι → ι → ℚ) (l : ι → ℤ) :
    ((form A (liftInt l) : ℚ) : K) = form (extend A) (liftInt l) := by
  rw [cast_form]
  have he : liftRat (K := K) (liftInt l) = liftInt l :=
    funext fun i => Rat.cast_intCast (l i)
  rw [he]

theorem cast_baseline (A : ι → ι → ℚ) (p : ι → ℚ) (b : ι → ℤ) (m : ℕ) :
    ((baseline A p b m : ℚ) : K) = baseline (extend A) (liftRat p) b m := by
  have hd : ((dot (gap A p) (liftInt b) : ℚ) : K) =
      dot (gap (extend A) (liftRat p)) (liftInt b) := by
    unfold dot
    rw [cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((gap A p i * (b i : ℚ) : ℚ) : K) = _
    rw [Rat.cast_mul, cast_gap, Rat.cast_intCast]
    rfl
  unfold baseline
  rw [Rat.cast_sub, Rat.cast_mul, pow_two, Rat.cast_mul, Rat.cast_natCast, cast_form,
    Rat.cast_mul, Rat.cast_natCast, hd, pow_two]

/-- One rational slope and denominator work simultaneously for every
choice of integer lower bounds and every residue. The additive correction
is rational as well, even when the optimization is stated over the reals. -/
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
            ∀ i, 0 < gap H (liftRat p) i → l i = b i := by
  obtain ⟨p, q, hp, hm, _, hL, hq⟩ := rational_maximum A hA hs hc
  refine ⟨p, q, hp, hm, hL, hq, ?_⟩
  intro b r
  obtain ⟨S, v, N, hS, h⟩ := eventual_quadratic H b r (denominator p)
    (liftRat p) q hs hc hp hm hL hq
  obtain ⟨x, hx⟩ := hS
  let l := fun i => x i + (N : ℤ) * q i
  let m := r + N * denominator p
  have hl : maximizes H b m l := ((h N le_rfl).2.1 l).mpr ⟨x, hx, rfl⟩
  have hv : form H (liftInt l) = baseline H (liftRat p) b m - v := ((h N le_rfl).2.2 l hl).1
  let w : ℚ := baseline A p b m - form A (liftInt l)
  have hw : (w : K) = v := by
    have hH : H = extend A := funext fun i => funext (hA i)
    unfold w
    rw [Rat.cast_sub, cast_baseline, cast_integer_value, ← hH, hv, sub_sub_cancel]
  refine ⟨S, w, N, ⟨x, hx⟩, ?_⟩
  rw [hw]
  exact h


end Kemeny.Support
end SupportSource

noncomputable section MinimumSource
/-!
# Extreme points and parity on the integer simplex

A symmetric quadratic form with the zero-sum curvature bound is strictly
concave across every nontrivial admissible integer midpoint. This excludes
split excess at a minimum and duplicate parity patterns at a maximum.
-/

namespace Kemeny.Offsets

variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K]
variable {H : ι → ι → K} {b x y z : ι → ℤ} {m : ℕ}

def minimizes (H : ι → ι → K) (b : ι → ℤ) (m : ℕ) (l : ι → ℤ) : Prop :=
  admissible b m l ∧ ∀ l', admissible b m l' → form H (liftInt l) ≤ form H (liftInt l')

theorem admissible_midpoint (hx : admissible b m x) (hy : admissible b m y)
    (hmid : ∀ i, x i + y i = 2 * z i) : admissible b m z := by
  constructor
  · have hs : (m : ℤ) + m = 2 * ∑ i, z i := by
      calc
        _ = ∑ i, (x i + y i) := by rw [Finset.sum_add_distrib, hx.1, hy.1]
        _ = ∑ i, 2 * z i := Finset.sum_congr rfl fun i _ => hmid i
        _ = _ := (Finset.mul_sum ..).symm
    omega
  · intro i
    have hxi := hx.2 i
    have hyi := hy.2 i
    specialize hmid i
    omega

variable [IsStrictOrderedRing K]

/-- Strict midpoint inequality for distinct integer points of equal mass. -/
theorem strict_midpoint (hsymm : ∀ i j, H i j = H j i)
    (hcurv : ∀ u, ∑ i, u i = 0 → ∑ i, u i ^ 2 ≤ 3 * (-form H u))
    (hx : admissible b m x) (hy : admissible b m y)
    (hmid : ∀ i, x i + y i = 2 * z i) (hne : x ≠ y) :
    form H (liftInt x) + form H (liftInt y) < 2 * form H (liftInt z) := by
  have hz := admissible_midpoint hx hy hmid
  let d : ι → K := fun i => (x i : K) - z i
  have hd : ∑ i, d i = 0 := by
    simp only [d, Finset.sum_sub_distrib, ← Int.cast_sum, hx.1, hz.1, sub_self]
  have hneg : form H d < 0 := by
    by_contra! hnonneg
    have hsum : ∑ i, d i ^ 2 = 0 :=
      le_antisymm (by linarith only [hcurv d hd, hnonneg])
        (Finset.sum_nonneg fun i _ => sq_nonneg _)
    apply hne
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg (d i))).mp hsum i (Finset.mem_univ _)
    have he : x i = z i := Int.cast_injective (α := K) (sub_eq_zero.mp (sq_eq_zero_iff.mp hi))
    specialize hmid i
    omega
  have hplus := form_expand hsymm (liftInt z) d 1
  have hminus := form_expand hsymm (liftInt z) d (-1)
  have plus : (fun i => liftInt z i + 1 * d i) = liftInt x := by
    funext i
    unfold liftInt d
    ring
  have minus : (fun i => liftInt z i + -1 * d i) = liftInt y := by
    funext i
    have hi : (x i : K) + y i = 2 * z i := by exact_mod_cast hmid i
    unfold liftInt d
    linarith only [hi]
  rw [plus] at hplus
  rw [minus] at hminus
  linarith only [hneg, hplus, hminus]

private def move [DecidableEq ι] (x : ι → ℤ) (i j t : ι) : ℤ :=
  x t + (if t = i then 1 else 0) - (if t = j then 1 else 0)

private theorem admissible_move [DecidableEq ι] (hx : admissible b m x)
    {j : ι} (hj : b j < x j) (i : ι) : admissible b m (move x i j) := by
  constructor
  · simp [move, Finset.sum_add_distrib, Finset.sum_sub_distrib, hx.1]
  · intro t
    have ht := hx.2 t
    unfold move
    by_cases he : t = j
    · subst t
      split_ifs <;> omega
    · split_ifs <;> omega

/-- At a minimum at most one coordinate exceeds its prescribed lower bound. -/
theorem minimizes_single_excess (hsymm : ∀ i j, H i j = H j i)
    (hcurv : ∀ u, ∑ i, u i = 0 → ∑ i, u i ^ 2 ≤ 3 * (-form H u))
    (hx : minimizes H b m x) {i j : ι} (hi : b i < x i) (hj : b j < x j) : i = j := by
  classical
  by_contra hij
  have hp := admissible_move hx.1 hj i
  have hn := admissible_move hx.1 hi j
  have hmid (t) : move x i j t + move x j i t = 2 * x t := by unfold move; ring
  have hne : move x i j ≠ move x j i := by
    intro he
    have := congrFun he i
    simp [move, hij] at this
    omega
  have hlt := strict_midpoint hsymm hcurv hp hn hmid hne
  linarith only [hlt, hx.2 _ hp, hx.2 _ hn]

/-- Two maximizers with the same coordinate parities coincide. -/
theorem maximizes_parity_unique (hsymm : ∀ i j, H i j = H j i)
    (hcurv : ∀ u, ∑ i, u i = 0 → ∑ i, u i ^ 2 ≤ 3 * (-form H u))
    (hx : maximizes H b m x) (hy : maximizes H b m y)
    (hpar : ∀ i, x i % 2 = y i % 2) : x = y := by
  by_contra hne
  let z := fun i => (x i + y i) / 2
  have hmid (i) : x i + y i = 2 * z i := by
    unfold z
    specialize hpar i
    omega
  have hz := admissible_midpoint hx.1 hy.1 hmid
  have hlt := strict_midpoint hsymm hcurv hx.1 hy.1 hmid hne
  linarith only [hlt, hx.2 _ hz, hy.2 _ hz]

/-- For a nonempty index set the full excess is placed on one index,
including the boundary case where the excess is zero. -/
theorem minimizes_vertex [Nonempty ι] (hsymm : ∀ i j, H i j = H j i)
    (hcurv : ∀ u, ∑ i, u i = 0 → ∑ i, u i ^ 2 ≤ 3 * (-form H u))
    (hx : minimizes H b m x) :
    ∃ i, x i = b i + ((m : ℤ) - ∑ j, b j) ∧ ∀ j, j ≠ i → x j = b j := by
  classical
  have hs : ∃ i, ∀ j, j ≠ i → x j = b j := by
    by_cases h : ∃ i, b i < x i
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, fun j hji => le_antisymm
        (le_of_not_gt fun hj => hji (minimizes_single_excess hsymm hcurv hx hj hi)) (hx.1.2 j)⟩
    · exact ⟨Classical.arbitrary ι, fun j _ => le_antisymm
        (le_of_not_gt fun hj => h ⟨j, hj⟩) (hx.1.2 j)⟩
  obtain ⟨i, hi⟩ := hs
  refine ⟨i, ?_, hi⟩
  have he : ∑ j, (x j - b j) = x i - b i :=
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ h => sub_eq_zero.mpr (hi j h)
  rw [Finset.sum_sub_distrib, hx.1.1] at he
  omega

/-- The common mass determines one remaining parity. Thus the number of
distinct maximizers in any finite family is at most two to the power of
the number of free coordinates. -/
theorem maximizers_card_le [Nonempty ι] (hsymm : ∀ i j, H i j = H j i)
    (hcurv : ∀ u, ∑ i, u i = 0 → ∑ i, u i ^ 2 ≤ 3 * (-form H u))
    (s : Finset (ι → ℤ)) (hs : ∀ l ∈ s, maximizes H b m l) :
    s.card ≤ 2 ^ (Fintype.card ι - 1) := by
  classical
  let a := Classical.arbitrary ι
  let t := Finset.univ.erase a
  let code := fun l : ι → ℤ => t.filter fun i => l i % 2 = 1
  have hcard : t.powerset.card = 2 ^ (Fintype.card ι - 1) := by
    rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn code
  · exact fun l _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro l hl l' hl' heq
    have hpar (i) (hi : i ∈ t) : l i % 2 = l' i % 2 := by
      have hiff : i ∈ code l ↔ i ∈ code l' := by rw [heq]
      simp only [code, Finset.mem_filter, hi, true_and] at hiff
      omega
    apply maximizes_parity_unique hsymm hcurv (hs l hl) (hs l' hl')
    intro i
    by_cases hia : i = a
    · subst i
      have hsum : (∑ j ∈ t, l j) % 2 = (∑ j ∈ t, l' j) % 2 := by
        rw [Finset.sum_int_mod, Finset.sum_int_mod t 2 l', Finset.sum_congr rfl hpar]
      unfold t at hsum
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub (Finset.mem_univ _),
        (hs l hl).1.1, (hs l' hl').1.1] at hsum
      omega
    · exact hpar i (Finset.mem_erase.mpr ⟨hia, Finset.mem_univ _⟩)


end Kemeny.Offsets
end MinimumSource

noncomputable section RationalSource
/-!
# Rationality of the fundamental matrix and the undirected quadratic form

Eliminate columns over the rationals, retaining consistency by a given
real solution. The real centered operator is injective by connectivity.
Thus every column of its real inverse agrees with the rational solution.
-/


namespace Kemeny

open FirstHit

section Descent

variable {I J : Type*}

/-- Real consistency of a rational linear system implies rational
consistency. The row type need not be finite. -/
theorem rational_solution (S : Finset J) (A : I → J → ℚ) (b : I → ℚ)
    (u : J → ℝ) (hu : ∀ i, ∑ j ∈ S, (A i j : ℝ) * u j = (b i : ℝ)) :
    ∃ v : J → ℚ, ∀ i, ∑ j ∈ S, A i j * v j = b i := by
  classical
  induction S using Finset.induction_on generalizing A b with
  | empty =>
    refine ⟨fun _ => 0, fun i => ?_⟩
    have he := hu i
    rw [Finset.sum_empty] at he ⊢
    exact_mod_cast he
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj] at hu
    by_cases hp : ∃ r, A r j ≠ 0
    · obtain ⟨r, hr⟩ := hp
      let c : I → ℚ := fun i => A i j / A r j
      let B : I → J → ℚ := fun i k => A i k - c i * A r k
      let d : I → ℚ := fun i => b i - c i * b r
      have hc (i : I) : c i * A r j = A i j := div_mul_cancel₀ _ hr
      have he (i : I) : ∑ k ∈ S, (B i k : ℝ) * u k = (d i : ℝ) := by
        have hat : (c i : ℝ) * A r j = A i j := by exact_mod_cast hc i
        have hh := congrArg (fun x => (c i : ℝ) * x) (hu r)
        rw [mul_add, ← mul_assoc, hat] at hh
        simp only [B, d, Rat.cast_sub, Rat.cast_mul, sub_mul, mul_assoc,
          Finset.sum_sub_distrib, ← Finset.mul_sum]
        linarith only [hu i, hh]
      obtain ⟨v, hv⟩ := ih B d he
      let t := (b r - ∑ k ∈ S, A r k * v k) / A r j
      refine ⟨fun k => if k = j then t else v k, fun i => ?_⟩
      simp only [Finset.sum_insert hj, ite_true]
      have hS : (∑ k ∈ S, A i k * (if k = j then t else v k)) =
          ∑ k ∈ S, A i k * v k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [ite_eq_right (show k ≠ j from fun e => hj (e ▸ hk))]
      have ht : A r j * t = b r - ∑ k ∈ S, A r k * v k := mul_div_cancel₀ _ hr
      have hv' := hv i
      simp only [B, d, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at hv'
      rw [hS, ← hc i, mul_assoc, ht]
      linarith only [hv']
    · push Not at hp
      have he (i : I) : ∑ k ∈ S, (A i k : ℝ) * u k = (b i : ℝ) := by
        simpa only [hp i, Rat.cast_zero, zero_mul, zero_add] using hu i
      obtain ⟨v, hv⟩ := ih A b he
      exact ⟨v, fun i => by rw [Finset.sum_insert hj, hp i, zero_mul, zero_add, hv]⟩

/-- A unique real solution of a rational linear system is rational.
No square or nonsingular representation is needed. -/
theorem rational_unique [Fintype J] (A : I → J → ℚ) (b : I → ℚ)
    (u : J → ℝ) (hu : ∀ i, ∑ j, (A i j : ℝ) * u j = (b i : ℝ))
    (huniq : ∀ w : J → ℝ, (∀ i, ∑ j, (A i j : ℝ) * w j = (b i : ℝ)) → u = w) :
    ∃ v : J → ℚ, ∀ j, u j = (v j : ℝ) := by
  obtain ⟨v, hv⟩ := rational_solution Finset.univ A b u hu
  have he : u = fun j => (v j : ℝ) := by
    apply huniq
    intro i
    simpa only [Rat.cast_sum, Rat.cast_mul] using congrArg (fun x : ℚ => (x : ℝ)) (hv i)
  exact ⟨v, fun j => congrFun he j⟩

end Descent

namespace DartGraph

variable {D V : Type*} [Fintype D] [DecidableEq D] [DecidableEq V] (G : DartGraph D V)

/-- Exact rational transition entries. -/
def kernelQ (i j : D) : ℚ :=
  if j ∈ (G.outgoing (G.tail (G.rev i))).erase (G.rev i) then
    1 / ((G.degree (G.tail (G.rev i)) : ℚ) - 1)
  else 0

theorem kernelQ_cast (i j : D) : (G.kernelQ i j : ℝ) = G.kernel i j := by
  unfold kernelQ kernel
  split <;> push_cast <;> rfl

/-- Rational entries of I − P + J/q. -/
def centeredQ (i j : D) : ℚ :=
  (if i = j then 1 else 0) - G.kernelQ i j + 1 / (Fintype.card D : ℚ)

theorem centeredQ_cast (hd : G.MinThree) (u : D → ℝ) (i : D) :
    ∑ j, (G.centeredQ i j : ℝ) * u j =
      (G.expansion hd (fun _ => 1) (fun _ => Nat.one_pos)).centered u i := by
  have he (j : D) : (G.centeredQ i j : ℝ) =
      (if i = j then 1 else 0) - G.kernel i j + 1 / (Fintype.card D : ℝ) := by
    unfold centeredQ
    split <;> push_cast <;> rw [G.kernelQ_cast]
  simp only [he, add_mul, sub_mul, ite_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    one_mul, zero_mul, Fintype.sum_ite_eq, ← Finset.mul_sum]
  change _ = u i - (∑ j, G.kernel i j * u j) + (∑ j, u j) / (Fintype.card D : ℝ)
  ring

/-- Rationality of the fundamental matrix for a connected dart graph.
Injectivity is used over the reals only. -/
theorem fundamental_rational (hd : G.MinThree) (hconn : G.Connected) :
    ∃ B : D → D → ℚ, ∀ i j, G.fundamental hd hconn i j = (B i j : ℝ) := by
  let E := G.expansion hd (fun _ => 1) (fun _ => Nat.one_pos)
  let F := G.fundamental hd hconn
  have hinj : Function.Injective E.centered := by
    apply E.centered_injective
    intro u hu
    exact G.harmonic_constant hd hconn u (fun i => (G.kernel_act u i).symm.trans (hu i))
  have hF : E.Fundamental F :=
    G.isFundamental hd hconn (fun _ => 1) (fun _ => Nat.one_pos)
  have cols (j : D) : ∃ v : D → ℚ, ∀ i, F i j = (v i : ℝ) := by
    let b : D → ℚ := fun i => if i = j then 1 else 0
    let u : D → ℝ := fun i => F i j
    have he : act F (fun k => (b k : ℝ)) = u := by
      funext i
      have hb (k : D) : (b k : ℝ) = if k = j then 1 else 0 := by
        unfold b
        split <;> simp
      simp [act, hb, u, mul_ite]
    have hu (i : D) : ∑ k, (G.centeredQ i k : ℝ) * u k = (b i : ℝ) := by
      rw [G.centeredQ_cast hd, ← he]
      exact hF _ i
    apply rational_unique G.centeredQ b u hu
    intro w hw
    apply hinj
    funext i
    exact (G.centeredQ_cast hd u i).symm.trans
      ((hu i).trans ((hw i).symm.trans (G.centeredQ_cast hd w i)))
  choose v hv using cols
  exact ⟨fun i j => v j i, fun i j => hv j i⟩

end DartGraph

namespace Doubling

variable {ι : Type*} [DecidableEq ι]

def rawQ (B : Dart ι → Dart ι → ℚ) (i j : ι) : ℚ :=
  2 * (∑ a : Bool, B (i, a) (i, a)) - (∑ a : Bool, ∑ c : Bool, B (i, a) (j, c)) +
    if i = j then 1 else 0

def HQ (B : Dart ι → Dart ι → ℚ) (i j : ι) : ℚ := (rawQ B i j + rawQ B j i) / 2

theorem HQ_cast (B : Dart ι → Dart ι → ℚ) (i j : ι) :
    (HQ B i j : ℝ) = H (fun d e => (B d e : ℝ)) i j := by
  have he (k l : ι) : (rawQ B k l : ℝ) = raw (fun d e => (B d e : ℝ)) k l := by
    unfold rawQ raw diagonal block
    split <;> push_cast <;> rfl
  unfold HQ H
  push_cast
  rw [he, he]

variable [Fintype ι] {V : Type*} [DecidableEq V]

/-- The undirected quadratic form has rational coefficients. -/
theorem H_rational (G : DartGraph (ι × Bool) V) (hd : G.MinThree) (hconn : G.Connected) :
    ∃ A : ι → ι → ℚ, ∀ i j, H (G.fundamental hd hconn) i j = (A i j : ℝ) := by
  obtain ⟨B, hB⟩ := G.fundamental_rational hd hconn
  have he : G.fundamental hd hconn = fun i j => (B i j : ℝ) :=
    funext fun i => funext (hB i)
  exact ⟨HQ B, fun i j => by rw [he, HQ_cast]⟩

end Doubling


end Kemeny
end RationalSource

noncomputable section CoreOptSource
/- Fixed-core synthesis. The chain starts at an arbitrary expanded dart. -/

namespace Kemeny
open Doubling Offsets Support
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [DecidableEq V]
variable (G : DartGraph (Dart ι) V) (hd : G.MinThree) (hc : G.Connected)

def unitExpansion := G.expansion hd (fun _ => 1) (fun _ => Nat.one_pos)

omit [Nonempty ι] in
theorem compatible (hr : ∀ d, (G.rev d).1 = d.1) : Compatible G (unitExpansion G hd) :=
  ⟨hd, hr, fun u d => (G.kernel_act u d).symm⟩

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
          ∀ i, 0 < gap M (liftRat p) i → l i = b i := by
  let E := unitExpansion G hd
  have hp : E.Poisson (G.fundamental hd hc) :=
    (G.isFundamental hd hc (fun _ => 1) (fun _ => Nat.one_pos)).poisson
  obtain ⟨A,hA⟩ := H_rational G hd hc
  obtain ⟨p,q,hs,hm,hL,hq,h⟩ :=
    rational_progressions A hA (symmetric _) ((compatible G hd hr).curvature hp)
  refine ⟨p,q,hs,hm,hL,hq,?_⟩
  intro b hb r
  obtain ⟨S,v,N,hS,h⟩ := h b r
  refine ⟨S,v,N,hS,?_⟩
  intro k hk
  obtain ⟨hu,hiff,hval⟩ := h k hk
  refine ⟨fun _ => (maximizesKemeny_iff hb hp).trans (hiff _), ?_, ?_⟩
  · intro l hl s
    exact (stretch_value hb hp hl s).le.trans (hu _ hl)
  · intro l hl hmax
    obtain ⟨heq,hpin⟩ := hval _ ((maximizesKemeny_iff hb hp).mp hmax)
    exact ⟨fun s => (stretch_value hb hp hl s).trans heq, hpin⟩

end Kemeny
end CoreOptSource

noncomputable section RealizeSource
namespace Kemeny.GraphK
open FirstHit Strand DartGraph Doubling Offsets Subdivide

/-- A comparison over all connected simple graphs of a specified size and
order. Both starting darts are arbitrary. -/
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

def dep (l : ι → ℤ) (d : Dart ι) := (l d.1).toNat - 1

omit [Fintype ι] [DecidableEq ι] [DecidableEq V] in
include hr in
theorem dep_symm (l : ι → ℤ) (d) : dep l (C.rev d) = dep l d := by
  simp [dep,hr]

def lengths (i : ι) : ℤ := depth hd (ψ.toDart (i,false)) + (1 : ℤ)

omit [Fintype ι] [DecidableEq ι] [DecidableEq V] [DecidableEq D] in
theorem length_pos (i : ι) : 0 < lengths ψ i := by unfold lengths; omega

omit [Fintype ι] [DecidableEq ι] [DecidableEq V] [DecidableEq D] in
include hr in
theorem dart_length (d : Dart ι) :
    (lengths ψ d.1).toNat = depth hd (ψ.toDart d) + 1 := by
  rcases d with ⟨i,b⟩
  have h : C.rev (i,false) = (i,true) := by
    refine Prod.ext (hr _) ?_
    cases he : (C.rev (i,false)).2
    · exact (C.fixedFree (i,false) (Prod.ext (hr _) he)).elim
    rfl
  cases b
  · simp [lengths]
  · change (lengths ψ i).toNat = depth hd (ψ.toDart (i,true)) + 1
    rw [← h,ψ.rev]
    change _ = depth hd (back hd (ψ.toDart (i,false))) + 1
    rw [(backwards hd _).2]
    simp [lengths]

omit [Fintype ι] [DecidableEq ι] [DecidableEq V] [DecidableEq D] in
include hr in
theorem original_legal (hs : Simple G) : Legal C (dep (lengths ψ)) := by
  apply (ψ.legal _ (depth hd) (fun i => by simp [dep,dart_length ψ hr])).mpr
  exact legal_of_simple hd hs

omit [DecidableEq ι] [DecidableEq V] [DecidableEq D] in
include hr in
theorem length_sum (hc : G.Connected) (e : ι) {m : ℕ} (hm : Fintype.card D = 2*m) :
    ∑ i, lengths ψ i = (m : ℤ) := by
  have he := Fintype.card_congr (index hd hc (ψ.toDart (e,false)))
  rw [hm] at he
  have eq : ∑ d : Dart ι, (lengths ψ d.1).toNat = 2*m := by
    simp only [dart_length ψ hr,← he,Pos,Fintype.card_sigma,Fintype.card_fin]
    exact Equiv.sum_comp ψ.toDart (fun i => depth hd i + 1)
  have ep : 2 * ∑ i, (lengths ψ i).toNat = 2*m := by
    rw [← eq,Fintype.sum_prod_type]
    simp [two_mul,Finset.sum_add_distrib]
  have en : ∑ i, (lengths ψ i).toNat = m := by omega
  rw [← en, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun i _ => (Int.toNat_of_nonneg (length_pos ψ i).le).symm)

variable [Fintype V] [Fintype W] (h3 : C.MinThree) (cc : C.Connected)
variable {b l : ι → ℤ} {m : ℕ} (hb : ∀ i, 0 < b i)

include hr cc in
theorem compare (hg : G.Connected) (hm : Fintype.card D = 2*m)
    (best : Best G) (e : ι) (hL : admissible b m (lengths ψ))
    (hl : admissible b m l) (leg : Legal C (dep l))
    (i : (stretch (unitExpansion C h3) hb hl).State)
    (j : (stretch (unitExpansion C h3) hb hL).State) :
    (stretch (unitExpansion C h3) hb hl).kemeny i ≤
      (stretch (unitExpansion C h3) hb hL).kemeny j := by
  let hw := dep_symm hr l
  let H := graph hw
  let : Fintype (Set.range (label hw)) :=
    Fintype.ofSurjective H.tail (by rintro ⟨_,s,rfl⟩; exact ⟨s,rfl⟩)
  have hs : Simple H := (roundtrip hw h3 cc (e,false)).mpr leg
  have ch : H.Connected := connected hw cc
  let E := stretch (unitExpansion C h3) hb hl
  have hx (d : Dart ι) : E.x d = dep l d + 1 := by
    have := (hb d.1).trans_le (hl.2 d.1)
    change (l d.1).toNat = (l d.1).toNat - 1 + 1
    omega
  have edges : Fintype.card (Site (dep l)) = Fintype.card D := by
    have ht : E.total = 2*(m : ℝ) := stretch_total hb _ hl
    rw [Expansion.total_eq_card] at ht
    have hn : Fintype.card E.State = 2*m := by exact_mod_cast ht
    rw [hm,← hn,total,Fintype.card_sigma]
    simp only [Fintype.card_fin,hx]
  have verts : Fintype.card (Set.range (label hw)) = Fintype.card W := by
    have ta := expanded_count hw h3
    have tb := card_balance hd
    have card : Fintype.card (Dart ι) = Fintype.card (Start G) := Fintype.card_congr ψ.toDart
    rw [ψ.count,vertex_core,card,edges] at ta
    omega
  obtain ⟨f,hf⟩ := realizes E (recoverIso hw h3)
    (fun d => by rw [hx]; exact congrArg Nat.succ (recover hw h3 d).2.symm)
    (fun _ _ => rfl) ch (e,false)
  obtain ⟨g,hg'⟩ := realizes (stretch (unitExpansion C h3) hb hL) ψ
    (dart_length ψ hr) (fun _ _ => rfl) hg (e,false)
  rw [← hf,← hg']
  exact best _ _ H (min_two hw h3) ch hs edges verts (f i) (g j)

end Kemeny.GraphK
end RealizeSource

noncomputable section BridgeSource
/-!
# Diagonal entries and bridges

The signed unit source on the two darts of one edge has zero sum. Its
Poisson potential yields a nonnegative norm loss exactly twice the excess
of the corresponding diagonal entry over two. The zero-loss potentials
are constant on outgoing fibers and produce a cut across the chosen edge.
-/


namespace Kemeny.Doubling

open FirstHit

variable {ι V : Type*} (G : DartGraph (Dart ι) V)

/-- A cut whose only crossing edge is e, oriented from false to true. -/
def Bridge (e : ι) : Prop :=
  ∃ S : Set V, G.tail (e, false) ∈ S ∧ G.tail (e, true) ∉ S ∧
    ∀ d, d.1 ≠ e → (G.tail d ∈ S ↔ G.tail (G.rev d) ∈ S)

/-- A walk between the endpoints after deleting both darts of e.
For a loop the length-zero walk is allowed. -/
def Bypass (e : ι) : Prop :=
  Relation.ReflTransGen
    (fun v w => ∃ d : Dart ι, d.1 ≠ e ∧ G.tail d = v ∧ G.tail (G.rev d) = w)
    (G.tail (e, false)) (G.tail (e, true))

theorem bridge_iff_no_bypass (hr : ∀ d, (G.rev d).1 = d.1) (e : ι) :
    Bridge G e ↔ ¬ Bypass G e := by
  let R : V → V → Prop := fun v w =>
    ∃ d : Dart ι, d.1 ≠ e ∧ G.tail d = v ∧ G.tail (G.rev d) = w
  constructor
  · rintro ⟨S, ha, hb, hs⟩ hp
    have hstep (v w : V) (h : R v w) : v ∈ S → w ∈ S := by
      obtain ⟨d, hd, rfl, rfl⟩ := h
      exact (hs d hd).mp
    have hw (w : V) (h : Relation.ReflTransGen R (G.tail (e, false)) w) : w ∈ S := by
      induction h with
      | refl => exact ha
      | tail _ h ih => exact hstep _ _ h ih
    exact hb (hw _ hp)
  · intro hp
    refine ⟨{v | Relation.ReflTransGen R (G.tail (e, false)) v}, .refl, hp, ?_⟩
    intro d hd
    constructor
    · intro h
      exact Relation.ReflTransGen.tail h ⟨d, hd, rfl, rfl⟩
    · intro h
      exact Relation.ReflTransGen.tail h ⟨G.rev d, by rw [hr]; exact hd, rfl, by rw [G.invol]⟩

variable [Fintype ι] [DecidableEq ι] [DecidableEq V]

def edgeCharge (e : ι) (d : Dart ι) : ℝ :=
  (if d = (e, false) then 1 else 0) - (if d = (e, true) then 1 else 0)

omit [DecidableEq V] in
theorem edgeCharge_sum (e : ι) : ∑ d, edgeCharge e d = 0 := by
  simp [edgeCharge, Finset.sum_sub_distrib]

omit [DecidableEq V] in
theorem edgeCharge_sq (e : ι) : ∑ d, edgeCharge e d ^ 2 = 2 := by
  have he (d : Dart ι) : edgeCharge e d ^ 2 =
      (if d = (e, false) then 1 else 0) + (if d = (e, true) then 1 else 0) := by
    by_cases h : d = (e, false)
    · simp [h, edgeCharge]
    by_cases h' : d = (e, true)
    · simp [h', edgeCharge]
    simp [edgeCharge, h, h']
  simp [he, Finset.sum_add_distrib, one_add_one_eq_two]

omit [Fintype ι] [DecidableEq V] in
theorem edgeCharge_zero {e : ι} (d : Dart ι) (hd : d.1 ≠ e) : edgeCharge e d = 0 := by
  have h (b : Bool) : d ≠ (e, b) := fun he => hd (congrArg Prod.fst he)
  simp [edgeCharge, h]

omit [DecidableEq V] in
theorem diag_potential (F : Dart ι → Dart ι → ℝ) (e : ι) :
    H F e e = 1 + act F (edgeCharge e) (e, false) - act F (edgeCharge e) (e, true) := by
  simp [H, raw, diagonal, block, act, edgeCharge,
    mul_sub, Finset.sum_sub_distrib, mul_ite]
  ring

variable (hd : G.MinThree) (hc : G.Connected)

def potential (e : ι) : Dart ι → ℝ := act (G.fundamental hd hc) (edgeCharge e)

/-- Exact diagonal excess in terms of the local norm losses. -/
theorem diag_loss (e : ι) :
    2 * (H (G.fundamental hd hc) e e - 2) =
      ∑ d, G.weight d * G.jump (potential G hd hc e) d ^ 2 := by
  let u := potential G hd hc e
  have hz (d) : edgeCharge e d = u d - G.transition u d :=
    G.poisson hd hc (edgeCharge_sum e) d
  have he : (∑ d, u d ^ 2) - (∑ d, G.transition u d ^ 2) =
      2 * (∑ d, edgeCharge e d * u d) - (∑ d, edgeCharge e d ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hz]
    ring
  have ha : (∑ d, edgeCharge e d * u d) = u (e, false) - u (e, true) := by
    simp [edgeCharge, sub_mul, Finset.sum_sub_distrib, ite_mul]
  rw [← G.norm_loss hd, he, ha, edgeCharge_sq, diag_potential]
  unfold u potential
  ring

theorem diag_ge_two (e : ι) : 2 ≤ H (G.fundamental hd hc) e e := by
  have hn : 0 ≤ ∑ d, G.weight d * G.jump (potential G hd hc e) d ^ 2 :=
    Finset.sum_nonneg fun d _ => mul_nonneg (by linarith [G.weight_ge hd d]) (sq_nonneg _)
  linarith only [hn, diag_loss G hd hc e]

theorem bridge_of_diag_eq_two (e : ι) (he : H (G.fundamental hd hc) e e = 2) :
    Bridge G e := by
  let u := potential G hd hc e
  have hw (d : Dart ι) : 0 < G.weight d := by linarith [G.weight_ge hd d]
  have hzero : ∑ d, G.weight d * G.jump u d ^ 2 = 0 := by
    rw [← diag_loss G hd hc e, he, sub_self, mul_zero]
  have hj (d) : G.jump u d = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (hw k).le (sq_nonneg _))).mp hzero d (Finset.mem_univ d)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (hw d).ne')
  have hm (d) : G.mean u (G.tail d) = u d := by
    have hdeg := G.degree_ge hd d
    have hp : 0 < (G.degree (G.tail d) : ℝ) / ((G.degree (G.tail d) : ℝ) - 1) :=
      div_pos (by linarith) (by linarith)
    have h := hj d
    rw [DartGraph.jump] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hp.ne')).symm
  have hdiff : 1 + u (e, false) - u (e, true) = 2 :=
    (diag_potential _ e).symm.trans he
  refine ⟨{v | G.mean u v = u (e, false)}, hm _, ?_, ?_⟩
  · change G.mean u (G.tail (e, true)) ≠ u (e, false)
    rw [hm]
    linarith only [hdiff]
  · intro d hne
    have hr : G.transition u d = u (G.rev d) := by
      have h := G.transition_rev hd u (G.rev d)
      rw [G.invol, hj, sub_zero] at h
      exact h
    have hz : edgeCharge e d = u d - G.transition u d :=
      G.poisson hd hc (edgeCharge_sum e) d
    rw [edgeCharge_zero d hne, hr] at hz
    change G.mean u (G.tail d) = _ ↔ G.mean u (G.tail (G.rev d)) = _
    rw [hm, hm, sub_eq_zero.mp hz.symm]

include hd in
private theorem transition_tail (f : V → ℝ) (d : Dart ι) :
    G.transition (fun k => f (G.tail k)) d = f (G.tail (G.rev d)) := by
  rw [← G.kernel_act]
  calc
    _ = ∑ k, G.kernel d k * f (G.tail (G.rev d)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold DartGraph.kernel
      split
      · rename_i hk
        dsimp only
        rw [(Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2]
      · rw [zero_mul, zero_mul]
    _ = _ := by rw [← Finset.sum_mul, G.kernel_row hd, one_mul]

include hd hc in
/-- On unpaired directed lengths every nonconstant tail potential supplies a
nontrivial zero-sum perturbation of zero loss. -/
theorem unpaired_null (f : V → ℝ)
    (hne : ∃ i j, f (G.tail i) ≠ f (G.tail j)) :
    let u := fun d => f (G.tail d)
    let z := fun d => u d - G.transition u d
    z ≠ 0 ∧ (∑ d, z d) = 0 ∧
      (∑ d, z d * act (G.fundamental hd hc) z d) - (1 / 2) * (∑ d, z d ^ 2) = 0 := by
  intro u z
  have hn : z ≠ 0 := by
    intro he
    have h (i) : G.transition u i = u i := by
      have h0 : u i - G.transition u i = 0 := congrFun he i
      exact (sub_eq_zero.mp h0).symm
    obtain ⟨i,j,hij⟩ := hne
    exact hij (G.harmonic_constant hd hc u h i j)
  have hv (d) : G.transition u d = u (G.rev d) := transition_tail G hd f d
  have hz : ∑ d, z d = 0 := by
    simp only [z, hv, Finset.sum_sub_distrib, Equiv.sum_comp, sub_self]
  refine ⟨hn,hz,?_⟩
  let a := act (G.fundamental hd hc) z
  have ha (i) : G.transition (fun k => a k - u k) i = a i - u i := by
    have hp : u i - G.transition u i = a i - G.transition a i := G.poisson hd hc hz i
    have he : G.transition (fun k => a k - u k) i = G.transition a i - G.transition u i := by
      simp only [DartGraph.transition, Finset.sum_sub_distrib, sub_div]
    rw [he]
    linarith only [hp]
  obtain ⟨i,_,_⟩ := hne
  let c := a i - u i
  have he (j) : act (G.fundamental hd hc) z j = u j + c := by
    have h : a j - u j = c := G.harmonic_constant hd hc _ ha j i
    change a j = _
    linarith only [h]
  have hp (j) : z j * act (G.fundamental hd hc) z j - (1 / 2) * z j ^ 2 =
      (1 / 2) * (u j ^ 2 - u (G.rev j) ^ 2) + z j * c := by
    rw [he]
    simp only [z, hv]
    ring
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun j _ => hp j),
    Finset.sum_add_distrib, ← Finset.sum_mul, hz, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Equiv.sum_comp G.rev (fun j => u j ^ 2)]
  ring


variable (hr : ∀ d, (G.rev d).1 = d.1)
include hr

omit [Fintype ι] [DecidableEq ι] [DecidableEq V] in
private theorem rev_false (e : ι) : G.rev (e, false) = (e, true) := by
  have h := hr (e, false)
  have hn := G.fixedFree (e, false)
  generalize G.rev (e, false) = r at h hn ⊢
  obtain ⟨i, b⟩ := r
  cases b <;> simp_all

omit [Fintype ι] [DecidableEq ι] [DecidableEq V] in
private theorem rev_true (e : ι) : G.rev (e, true) = (e, false) := by
  rw [← rev_false G hr e, G.invol]

theorem diag_eq_two_of_bridge (e : ι) (hb : Bridge G e) :
    H (G.fundamental hd hc) e e = 2 := by
  classical
  obtain ⟨S, ha, hb, hs⟩ := hb
  let f : V → ℝ := fun v => if v ∈ S then 1 else 0
  let g : Dart ι → ℝ := fun d => f (G.tail d)
  let u := potential G hd hc e
  have hg (d) : edgeCharge e d = g d - G.transition g d := by
    unfold g
    rw [transition_tail G hd]
    by_cases h : d.1 = e
    · obtain ⟨i, b⟩ := d
      change i = e at h
      subst i
      cases b <;> simp [edgeCharge, rev_false G hr, rev_true G hr, f, ha, hb]
    · rw [edgeCharge_zero d h]
      simp [f, hs d h]
  have hdiff (d) : G.transition (fun k => u k - g k) d = u d - g d := by
    have hz : edgeCharge e d = u d - G.transition u d :=
      G.poisson hd hc (edgeCharge_sum e) d
    have he : G.transition (fun k => u k - g k) d = G.transition u d - G.transition g d := by
      simp only [DartGraph.transition, Finset.sum_sub_distrib, sub_div]
    rw [he]
    linarith only [hz, hg d]
  have hu := G.harmonic_constant hd hc _ hdiff (e, false) (e, true)
  change u (e, false) - g (e, false) = u (e, true) - g (e, true) at hu
  simp only [g, f, ite_eq_left ha, ite_eq_right hb] at hu
  rw [diag_potential]
  change 1 + u (e, false) - u (e, true) = 2
  linarith only [hu]

/-- The minimum possible diagonal occurs exactly on bridges. -/
theorem diag_eq_two_iff (e : ι) :
    H (G.fundamental hd hc) e e = 2 ↔ Bridge G e :=
  ⟨bridge_of_diag_eq_two G hd hc e, diag_eq_two_of_bridge G hd hc hr e⟩

theorem diag_eq_two_iff_no_bypass (e : ι) :
    H (G.fundamental hd hc) e e = 2 ↔ ¬ Bypass G e :=
  (diag_eq_two_iff G hd hc hr e).trans (bridge_iff_no_bypass G hr e)

theorem diag_gt_two_iff (e : ι) :
    2 < H (G.fundamental hd hc) e e ↔ Bypass G e := by
  have h := diag_eq_two_iff_no_bypass G hd hc hr e
  constructor
  · intro hgt
    by_contra hn
    exact hgt.ne' (h.mpr hn)
  · exact fun hp => lt_of_le_of_ne (diag_ge_two G hd hc e) (fun he => h.mp he.symm hp)

theorem diag_gt_two_loop (e : ι) (hloop : G.tail (e, false) = G.tail (e, true)) :
    2 < H (G.fundamental hd hc) e e := by
  apply (diag_gt_two_iff G hd hc hr e).mpr
  unfold Bypass
  rw [hloop]

/-- A parallel edge in either orientation is already a bypass. -/
theorem diag_gt_two_parallel (e : ι) (d : Dart ι) (hne : d.1 ≠ e)
    (ha : G.tail d = G.tail (e, false)) (hb : G.tail (G.rev d) = G.tail (e, true)) :
    2 < H (G.fundamental hd hc) e e :=
  (diag_gt_two_iff G hd hc hr e).mpr (.single ⟨d, hne, ha, hb⟩)


end Kemeny.Doubling
end BridgeSource

noncomputable section DiagonalSource
/-!
# Diagonal entries via endpoint effective resistance

The resistance of an edge is the mean of the two weights from the norm
loss identity. A signed dart source gives a vertex potential whose scaled
gradient has unit divergence from the false endpoint to the true one.
-/


namespace Kemeny.Doubling

variable {ι V : Type*} (G : DartGraph (Dart ι) V)
variable [Fintype ι] [DecidableEq ι] [DecidableEq V]
variable (hd : G.MinThree) (hc : G.Connected) (hr : ∀ d, (G.rev d).1 = d.1)

/-- The edge resistance attached to either of its two darts. -/
def resistance (d : Dart ι) : ℝ := (G.weight d + G.weight (G.rev d)) / 2

omit [DecidableEq ι] in
theorem resistance_rev (d : Dart ι) : resistance G (G.rev d) = resistance G d := by
  rw [resistance, G.invol, add_comm, resistance]

include hd in
omit [DecidableEq ι] in
theorem resistance_pos (d : Dart ι) : 0 < resistance G d := by
  unfold resistance
  linarith only [G.weight_ge hd d, G.weight_ge hd (G.rev d)]

include hd in
omit [DecidableEq ι] in
private theorem recover (u : Dart ι → ℝ) (d : Dart ι) :
    u d = G.mean u (G.tail d) + (1 + G.weight d) / 2 * G.jump u d := by
  have hdeg := G.degree_ge hd d
  have h₀ : (G.degree (G.tail d) : ℝ) ≠ 0 := by linarith
  have h₁ : (G.degree (G.tail d) : ℝ) - 1 ≠ 0 := by linarith
  unfold DartGraph.weight DartGraph.jump
  field_simp
  ring

include hr

omit [Fintype ι] [DecidableEq ι] [DecidableEq V] in
theorem rev_endpoint (e : ι) : G.rev (e, false) = (e, true) := by
  have h := hr (e, false)
  have hn := G.fixedFree (e, false)
  generalize G.rev (e, false) = d at h hn ⊢
  obtain ⟨i, b⟩ := d
  cases b <;> simp_all

omit [Fintype ι] [DecidableEq V] in
theorem charge_rev (e : ι) (d : Dart ι) : edgeCharge e (G.rev d) = -edgeCharge e d := by
  by_cases h : d.1 = e
  · have ht : G.rev (e, true) = (e, false) := by rw [← rev_endpoint G hr e, G.invol]
    obtain ⟨i, b⟩ := d
    change i = e at h
    subst i
    cases b <;> simp [edgeCharge, rev_endpoint G hr, ht]
  · rw [edgeCharge_zero d h, edgeCharge_zero _ (by rw [hr]; exact h), neg_zero]

theorem jump_antisymmetric (e : ι) (d : Dart ι) :
    G.jump (potential G hd hc e) (G.rev d) = -G.jump (potential G hd hc e) d := by
  let u := potential G hd hc e
  have hz (k) : edgeCharge e k = u k - G.transition u k :=
    G.poisson hd hc (edgeCharge_sum e) k
  have he := G.transition_rev hd u (G.rev d)
  rw [G.invol] at he
  change G.jump u (G.rev d) = -G.jump u d
  linarith only [he, G.transition_rev hd u d, hz d, hz (G.rev d), charge_rev G hr e d]

theorem charge_drop (e : ι) (d : Dart ι) :
    let u := potential G hd hc e
    edgeCharge e d = G.mean u (G.tail d) - G.mean u (G.tail (G.rev d)) +
      resistance G d * G.jump u d := by
  intro u
  have hz : edgeCharge e d = u d - G.transition u d :=
    G.poisson hd hc (edgeCharge_sum e) d
  have he := G.transition_rev hd u (G.rev d)
  have hj : G.jump u (G.rev d) = -G.jump u d := jump_antisymmetric G hd hc hr e d
  rw [G.invol, hj] at he
  have hu := recover G hd u (G.rev d)
  rw [hj] at hu
  unfold resistance
  linarith only [hz, he, hu, recover G hd u d]

/-- Current oriented from the tail of d to the tail of its reverse. -/
def current (U : V → ℝ) (d : Dart ι) : ℝ :=
  (U (G.tail d) - U (G.tail (G.rev d))) / resistance G d

/-- Kirchhoff's equation. A loop injects and withdraws at the same vertex. -/
def UnitPotential (e : ι) (U : V → ℝ) : Prop :=
  ∀ v, ∑ d ∈ G.outgoing v, current G U d = ∑ d ∈ G.outgoing v, edgeCharge e d

def vertexPotential (e : ι) (v : V) : ℝ :=
  resistance G (e, false) * G.mean (potential G hd hc e) v

omit [DecidableEq ι] in
theorem resistance_pair (e : ι) : resistance G (e, true) = resistance G (e, false) := by
  rw [← rev_endpoint G hr e, resistance_rev]

theorem charge_resistance (e : ι) (d : Dart ι) :
    resistance G (e, false) * edgeCharge e d = resistance G d * edgeCharge e d := by
  by_cases h : d.1 = e
  · obtain ⟨i, b⟩ := d
    change i = e at h
    subst i
    cases b
    · rfl
    · rw [resistance_pair G hr]
  · rw [edgeCharge_zero d h, mul_zero, mul_zero]

theorem vertex_current (e : ι) (d : Dart ι) :
    current G (vertexPotential G hd hc e) d =
      edgeCharge e d - resistance G (e, false) * G.jump (potential G hd hc e) d := by
  have he := charge_drop G hd hc hr e d
  dsimp only at he
  unfold current vertexPotential
  apply (div_eq_iff (resistance_pos G hd d).ne').mpr
  have hm := congrArg (fun x => resistance G (e, false) * x) he
  rw [charge_resistance G hr e d] at hm
  linarith only [hm]

theorem vertex_network (e : ι) : UnitPotential G e (vertexPotential G hd hc e) := by
  intro v
  simp_rw [vertex_current G hd hc hr, Finset.sum_sub_distrib,
    ← Finset.mul_sum, G.sum_jump, mul_zero, sub_zero]

theorem diag_jump (e : ι) :
    H (G.fundamental hd hc) e e = 2 + G.jump (potential G hd hc e) (e, false) := by
  let u := potential G hd hc e
  have hz : edgeCharge e (G.rev (e, false)) =
      u (G.rev (e, false)) - G.transition u (G.rev (e, false)) :=
    G.poisson hd hc (edgeCharge_sum e) _
  rw [G.transition_rev hd, rev_endpoint G hr e] at hz
  have hminus : edgeCharge e (e, true) = -1 := by simp [edgeCharge]
  rw [hminus] at hz
  rw [diag_potential]
  change 1 + u (e, false) - u (e, true) = 2 + G.jump u (e, false)
  linarith only [hz]

/-- The diagonal entry and unit-current voltage use the same normalized
potential. Both terminals may coincide. -/
theorem diag_voltage (e : ι) :
    let U := vertexPotential G hd hc e
    let r := resistance G (e, false)
    UnitPotential G e U ∧
      H (G.fundamental hd hc) e e =
        2 + 1 / r - (U (G.tail (e, false)) - U (G.tail (e, true))) / r ^ 2 := by
  intro U r
  refine ⟨vertex_network G hd hc hr e, ?_⟩
  have hp : r ≠ 0 := (resistance_pos G hd (e, false)).ne'
  have he := vertex_current G hd hc hr e (e, false)
  have hplus : edgeCharge e (e, false) = 1 := by simp [edgeCharge]
  rw [current, rev_endpoint G hr, hplus] at he
  change (U (G.tail (e, false)) - U (G.tail (e, true))) / r =
      1 - r * G.jump (potential G hd hc e) (e, false) at he
  rw [div_eq_iff hp] at he
  rw [diag_jump G hd hc hr, he]
  field_simp
  ring

omit hr

/-- Charge at each vertex, including simultaneous injection and
withdrawal at the vertex of a loop. -/
theorem charge_at_vertex (e : ι) (v : V) :
    (∑ d ∈ G.outgoing v, edgeCharge e d) =
      (if G.tail (e, false) = v then 1 else 0) -
        (if G.tail (e, true) = v then 1 else 0) := by
  simp [edgeCharge, Finset.sum_sub_distrib, DartGraph.outgoing]

theorem UnitPotential.work {e : ι} {U : V → ℝ} (hU : UnitPotential G e U) (W : V → ℝ) :
    (∑ d, W (G.tail d) * current G U d) = W (G.tail (e, false)) - W (G.tail (e, true)) := by
  have hz (v : V) : ∑ d ∈ G.outgoing v, (current G U d - edgeCharge e d) = 0 := by
    rw [Finset.sum_sub_distrib, hU v, sub_self]
  have he := G.sum_tail_mul hz W
  simp only [mul_sub, Finset.sum_sub_distrib] at he
  rw [sub_eq_zero.mp he]
  simp [edgeCharge, mul_sub, Finset.sum_sub_distrib, mul_ite]

omit [DecidableEq ι] in
/-- Summation by parts on all darts counts each unoriented edge twice. -/
theorem work_pair (U W : V → ℝ) :
    2 * (∑ d, W (G.tail d) * current G U d) =
      ∑ d, (W (G.tail d) - W (G.tail (G.rev d))) *
        (U (G.tail d) - U (G.tail (G.rev d))) / resistance G d := by
  have hr : (∑ d, W (G.tail (G.rev d)) * current G U (G.rev d)) =
      ∑ d, W (G.tail d) * current G U d :=
    Equiv.sum_comp G.rev (fun d => W (G.tail d) * current G U d)
  rw [two_mul]
  calc
    _ = (∑ d, W (G.tail d) * current G U d) +
        (∑ d, W (G.tail (G.rev d)) * current G U (G.rev d)) := by rw [hr]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [current, current, G.invol, resistance_rev]
      ring

/-- The terminal drop is independent of the solution, even when V
contains vertices incident to no dart. -/
theorem UnitPotential.drop_unique {e : ι} {U W : V → ℝ}
    (hU : UnitPotential G e U) (hW : UnitPotential G e W) :
    U (G.tail (e, false)) - U (G.tail (e, true)) =
      W (G.tail (e, false)) - W (G.tail (e, true)) := by
  have he := work_pair G W U
  have hf := work_pair G U W
  rw [UnitPotential.work G hW U] at he
  rw [UnitPotential.work G hU W] at hf
  have h := he.trans (Eq.trans (Finset.sum_congr rfl
    (fun d _ => by rw [mul_comm (U (G.tail d) - _) (W (G.tail d) - _)])) hf.symm)
  linarith only [h]

theorem UnitPotential.power {e : ι} {U : V → ℝ} (hU : UnitPotential G e U) :
    2 * (U (G.tail (e, false)) - U (G.tail (e, true))) =
      ∑ d, (U (G.tail d) - U (G.tail (G.rev d))) ^ 2 / resistance G d := by
  rw [← UnitPotential.work G hU U, work_pair]
  simp only [sq]

include hd in
theorem UnitPotential.drop_nonneg {e : ι} {U : V → ℝ} (hU : UnitPotential G e U) :
    0 ≤ U (G.tail (e, false)) - U (G.tail (e, true)) := by
  have he := UnitPotential.power G hU
  have hn : 0 ≤ 2 * (U (G.tail (e, false)) - U (G.tail (e, true))) := by
    rw [he]
    exact Finset.sum_nonneg fun d _ => div_nonneg (sq_nonneg _) (resistance_pos G hd d).le
  linarith only [hn]

include hd in
theorem UnitPotential.drop_zero_iff {e : ι} {U : V → ℝ} (hU : UnitPotential G e U) :
    U (G.tail (e, false)) - U (G.tail (e, true)) = 0 ↔
      G.tail (e, false) = G.tail (e, true) := by
  constructor
  · intro hz
    have he := UnitPotential.power G hU
    rw [hz, mul_zero] at he
    have hp (d : Dart ι) : current G U d = 0 := by
      have he' := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => div_nonneg (sq_nonneg _) (resistance_pos G hd k).le)).mp he.symm d
        (Finset.mem_univ d)
      have hu := (div_eq_zero_iff.mp he').resolve_right (resistance_pos G hd d).ne'
      rw [current, sq_eq_zero_iff.mp hu, zero_div]
    by_contra hn
    have hh := hU (G.tail (e, false))
    rw [charge_at_vertex] at hh
    simp [hp, Ne.symm hn] at hh
  · intro he
    rw [he, sub_self]

/-- Definition using only the resistive network and its two terminals. -/
def EffectiveResistance (e : ι) (R : ℝ) : Prop :=
  ∃ U : V → ℝ, UnitPotential G e U ∧
    R = U (G.tail (e, false)) - U (G.tail (e, true))

include hd hc hr in
theorem effective_exists_unique (e : ι) : ∃! R, EffectiveResistance G e R := by
  let U := vertexPotential G hd hc e
  have hU : UnitPotential G e U := vertex_network G hd hc hr e
  refine ⟨_, ⟨U, hU, rfl⟩, ?_⟩
  rintro R ⟨W, hW, rfl⟩
  exact UnitPotential.drop_unique G hW hU

include hr
/-- Intrinsic resistance formula. Any solution of the network equations
produces the same value, so no grounding convention is needed. -/
theorem diag_resistance {e : ι} {R : ℝ} (hR : EffectiveResistance G e R) :
    let r := resistance G (e, false)
    H (G.fundamental hd hc) e e = 2 + 1 / r - R / r ^ 2 := by
  obtain ⟨U, hU, rfl⟩ := hR
  rw [UnitPotential.drop_unique G hU (vertex_network G hd hc hr e)]
  exact (diag_voltage G hd hc hr e).2

theorem diag_excess {e : ι} {R : ℝ} (hR : EffectiveResistance G e R) :
    let r := resistance G (e, false)
    (H (G.fundamental hd hc) e e - 2) * r ^ 2 = r - R := by
  intro r
  have hr' : r ≠ 0 := (resistance_pos G hd (e, false)).ne'
  have h : H (G.fundamental hd hc) e e = 2 + 1 / r - R / r ^ 2 :=
    diag_resistance G hd hc hr hR
  rw [h]
  field_simp
  ring

include hd hc in
theorem resistance_bounds {e : ι} {R : ℝ} (hR : EffectiveResistance G e R) :
    0 ≤ R ∧ R ≤ resistance G (e, false) ∧
    (R = 0 ↔ G.tail (e, false) = G.tail (e, true)) ∧
    (R = resistance G (e, false) ↔ Bridge G e) := by
  have he := diag_excess G hd hc hr hR
  dsimp only at he
  obtain ⟨U, hU, rfl⟩ := hR
  refine ⟨UnitPotential.drop_nonneg G hd hU, ?_, UnitPotential.drop_zero_iff G hd hU, ?_⟩
  · exact sub_nonneg.mp (he ▸ mul_nonneg (sub_nonneg.mpr (diag_ge_two G hd hc e)) (sq_nonneg _))
  · rw [← diag_eq_two_iff G hd hc hr]
    constructor
    · intro h
      rw [h, sub_self] at he
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
        (pow_ne_zero 2 (resistance_pos G hd _).ne'))
    · intro h
      rw [h, sub_self, zero_mul] at he
      exact (sub_eq_zero.mp he.symm).symm

/-- Sharp upper bound from the local edge resistance, attained precisely
when the two terminals coincide. -/
theorem diag_local_bound (e : ι) :
    let r := resistance G (e, false)
    H (G.fundamental hd hc) e e ≤ 2 + 1 / r ∧
      (H (G.fundamental hd hc) e e = 2 + 1 / r ↔
        G.tail (e, false) = G.tail (e, true)) := by
  obtain ⟨R, hR, _⟩ := effective_exists_unique G hd hc hr e
  obtain ⟨hn, _, hz, _⟩ := resistance_bounds G hd hc hr hR
  intro r
  have hp : 0 < r := resistance_pos G hd _
  have he : H (G.fundamental hd hc) e e = 2 + 1 / r - R / r ^ 2 :=
    diag_resistance G hd hc hr hR
  rw [he, ← hz]
  refine ⟨sub_le_self _ (div_nonneg hn (sq_nonneg _)), ?_⟩
  rw [sub_eq_self, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hp.ne')]

include hd in
omit [DecidableEq ι] in
/-- Explicit edge resistance in terms of the degrees of its endpoints. -/
theorem resistance_degrees (e : ι) :
    resistance G (e, false) =
      1 - 1 / (G.degree (G.tail (e, false)) : ℝ) - 1 / (G.degree (G.tail (e, true)) : ℝ) := by
  have ha : (G.degree (G.tail (e, false)) : ℝ) ≠ 0 := by
    linarith [G.degree_ge hd (e, false)]
  have hb : (G.degree (G.tail (e, true)) : ℝ) ≠ 0 := by
    linarith [G.degree_ge hd (e, true)]
  rw [resistance, rev_endpoint G hr]
  unfold DartGraph.weight
  field_simp
  ring

theorem diag_le_five (e : ι) : H (G.fundamental hd hc) e e ≤ 5 := by
  have h := (diag_local_bound G hd hc hr e).1
  have hq : 1 / resistance G (e, false) ≤ 3 := by
    apply (div_le_iff₀ (resistance_pos G hd _)).mpr
    unfold resistance
    linarith only [G.weight_ge hd (e, false), G.weight_ge hd (G.rev (e, false))]
  linarith only [h, hq]

/-- Equality in the universal upper bound means a loop at a cubic vertex. -/
theorem diag_eq_five_iff (e : ι) :
    H (G.fundamental hd hc) e e = 5 ↔
      G.tail (e, false) = G.tail (e, true) ∧ G.degree (G.tail (e, false)) = 3 := by
  let r := resistance G (e, false)
  have hdg := G.degree_ge hd (e, false)
  have hpos : 0 < r := resistance_pos G hd _
  obtain ⟨hle, heq⟩ := diag_local_bound G hd hc hr e
  constructor
  · intro he
    have hq : 1 / r ≤ 3 := by
      apply (div_le_iff₀ hpos).mpr
      unfold r resistance
      linarith only [G.weight_ge hd (e, false), G.weight_ge hd (G.rev (e, false))]
    have hq' : 1 / r = 3 := by
      change H (G.fundamental hd hc) e e ≤ 2 + 1 / r at hle
      linarith only [hle, he, hq]
    have hloop := heq.mp (by rw [hq']; linarith)
    have hr' : r = 1 / 3 := by linarith only [(div_eq_iff hpos.ne').mp hq']
    have hdeg : (G.degree (G.tail (e, false)) : ℝ) ≠ 0 := by linarith
    unfold r at hr'
    rw [resistance_degrees G hd hr, ← hloop] at hr'
    field_simp at hr'
    have hh : (G.degree (G.tail (e, false)) : ℝ) = 3 := by linarith only [hr']
    exact ⟨hloop, by exact_mod_cast hh⟩
  · rintro ⟨hloop, hdeg⟩
    rw [heq.mpr hloop, resistance_degrees G hd hr, ← hloop, hdeg]
    norm_num

theorem diag_loop_formula (e : ι) (he : G.tail (e, false) = G.tail (e, true)) :
    H (G.fundamental hd hc) e e =
      3 + 2 / ((G.degree (G.tail (e, false)) : ℝ) - 2) := by
  have hdeg := G.degree_ge hd (e, false)
  have h₀ : (G.degree (G.tail (e, false)) : ℝ) ≠ 0 := by linarith
  have h₂ : (G.degree (G.tail (e, false)) : ℝ) - 2 ≠ 0 := by linarith
  rw [(diag_local_bound G hd hc hr e).2.mpr he, resistance, rev_endpoint G hr e]
  unfold DartGraph.weight
  rw [← he]
  field_simp
  ring

/-- A vertex-only statement of the network equations and the diagonal
formula. The voltage may be shifted by an additive constant. -/
theorem diag_network (e : ι) :
    let a := G.tail (e, false)
    let b := G.tail (e, true)
    let r := resistance G (e, false)
    ∃ U : V → ℝ, (∀ v, (∑ d ∈ G.outgoing v,
      (U v - U (G.tail (G.rev d))) / resistance G d) =
        (if a = v then 1 else 0) - (if b = v then 1 else 0)) ∧
      H (G.fundamental hd hc) e e = 2 + 1 / r - (U a - U b) / r ^ 2 := by
  intro a b r
  let U := vertexPotential G hd hc e
  obtain ⟨hnet, he⟩ := diag_voltage G hd hc hr e
  refine ⟨U, ?_, he⟩
  intro v
  calc
    _ = ∑ d ∈ G.outgoing v, current G U d := by
      refine Finset.sum_congr rfl fun d hd' => ?_
      rw [current, (Finset.mem_filter.mp hd').2]
    _ = _ := (hnet v).trans (charge_at_vertex G e v)


end Kemeny.Doubling
end DiagonalSource

noncomputable section ResistanceSource
/-!
# Inverse curvature on the zero-sum edge space

Each vertex contributes a clique on its incident darts. Parallel edges
and both incidences of a loop are counted with multiplicity. The local
operator is normalized for the quadratic form on undirected edges.
-/


namespace Kemeny.Resistance

open FirstHit Doubling Offsets

variable {ι V : Type*} [Fintype ι] [DecidableEq V] (G : DartGraph (Dart ι) V)

def flux (w : ι → ℝ) (i : Dart ι) : ℝ :=
  (duplicate w i - G.mean (duplicate w) (G.tail i)) / G.weight i

def L (w : ι → ℝ) (e : ι) : ℝ := ∑ b : Bool, flux G w (e,b)

def laplacian (w : ι → ℝ) (e : ι) : ℝ := L G w e / 2

/-- One incidence contributes conductance 1/(2(d-2)) to each member
of its tail fiber. An incidence on the same edge contributes zero. -/
theorem local_formula (hd : G.MinThree) (w : ι → ℝ) (e : ι) :
    laplacian G w e = ∑ b : Bool, ∑ j ∈ G.outgoing (G.tail (e,b)),
      (w e - w j.1) / (2 * ((G.degree (G.tail (e,b)) : ℝ) - 2)) := by
  rw [laplacian, L, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := G.degree_ge hd (e,b)
  have h₀ : (G.degree (G.tail (e,b)) : ℝ) ≠ 0 := by linarith
  have h₂ : (G.degree (G.tail (e,b)) : ℝ) - 2 ≠ 0 := by linarith
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [flux, DartGraph.mean, DartGraph.weight]
  rw [← DartGraph.degree]
  simp only [duplicate]
  field_simp

theorem sum_flux (w : ι → ℝ) (v : V) : ∑ i ∈ G.outgoing v, flux G w i = 0 := by
  by_cases he : G.outgoing v = ∅
  · simp [he]
  have h₀ : (G.degree v : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp he)
  calc
    _ = ∑ i ∈ G.outgoing v, (duplicate w i - G.mean (duplicate w) v) /
        (((G.degree v : ℝ) - 2) / G.degree v) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [flux, DartGraph.weight, (Finset.mem_filter.mp hi).2]
    _ = 0 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← DartGraph.degree, DartGraph.mean, mul_div_cancel₀ _ h₀, sub_self, zero_div]

theorem sum_laplacian (w : ι → ℝ) : ∑ e, laplacian G w e = 0 := by
  unfold laplacian L
  rw [← Finset.sum_div, ← Fintype.sum_prod_type (flux G w)]
  have h : ∑ i, flux G w i = 0 := by
    simpa using G.sum_tail_mul (sum_flux G w) (fun _ => 1)
  rw [h, zero_div]

private theorem pairing (x w : ι → ℝ) :
    dot x (laplacian G w) =
      (∑ i, (duplicate x i - G.mean (duplicate x) (G.tail i)) * flux G w i) / 2 := by
  simp only [sub_mul, Finset.sum_sub_distrib, G.sum_tail_mul (sum_flux G w)
    (G.mean (duplicate x)), sub_zero]
  rw [Fintype.sum_prod_type, Finset.sum_div]
  simp only [dot, laplacian, L, duplicate, ← Finset.mul_sum, mul_div_assoc]

theorem laplacian_symmetric (x w : ι → ℝ) :
    dot x (laplacian G w) = dot w (laplacian G x) := by
  rw [pairing, pairing]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold flux
  ring

omit [DecidableEq V] in
private theorem dot_comm (x y : ι → ℝ) : dot x y = dot y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [DecidableEq ι]
variable (hd : G.MinThree) (hc : G.Connected)

def response (y : ι → ℝ) := act (G.fundamental hd hc) (duplicate y)

def potential (y : ι → ℝ) (e : ι) : ℝ :=
  ((∑ b : Bool, response G hd hc y (e,b)) - y e) / 2

variable (hr : ∀ i, (G.rev i).1 = i.1) {y : ι → ℝ}

include hr

omit [DecidableEq ι] [DecidableEq V] [Fintype ι] in
private theorem pair_sum (u : Dart ι → ℝ) (i : Dart ι) :
    ∑ b : Bool, u (i.1,b) = u i + u (G.rev i) := by
  have h := hr i
  have hn := G.fixedFree i
  obtain ⟨e,b⟩ := i
  generalize G.rev (e,b) = r at *
  obtain ⟨f,c⟩ := r
  change f = e at h
  subst f
  cases b <;> cases c <;> simp_all [add_comm]

theorem potential_eq (hy : ∑ e, y e = 0) (i : Dart ι) :
    duplicate (potential G hd hc y) i =
      response G hd hc y i - G.jump (response G hd hc y) i / 2 := by
  have h := G.poisson hd hc (z := duplicate y) (by rw [sum_duplicate, hy, mul_zero]) (G.rev i)
  change duplicate y (G.rev i) = response G hd hc y (G.rev i) -
      G.transition (response G hd hc y) (G.rev i) at h
  rw [duplicate, hr, G.transition_rev hd] at h
  rw [duplicate, potential, pair_sum G hr _ i]
  linarith only [h]

theorem potential_mean (hy : ∑ e, y e = 0) (v : V) :
    G.mean (duplicate (potential G hd hc y)) v = G.mean (response G hd hc y) v := by
  unfold DartGraph.mean
  simp_rw [potential_eq G hd hc hr hy, Finset.sum_sub_distrib, ← Finset.sum_div,
    G.sum_jump, zero_div, sub_zero]

theorem potential_drop (hy : ∑ e, y e = 0) (i : Dart ι) :
    duplicate (potential G hd hc y) i =
      G.mean (response G hd hc y) (G.tail i) + G.weight i * G.jump (response G hd hc y) i / 2 := by
  have h := G.degree_ge hd i
  have h₀ : (G.degree (G.tail i) : ℝ) ≠ 0 := by linarith
  have h₁ : (G.degree (G.tail i) : ℝ) - 1 ≠ 0 := by linarith
  rw [potential_eq G hd hc hr hy, DartGraph.jump, DartGraph.weight]
  field_simp
  ring

theorem L_potential (hy : ∑ e, y e = 0) : L G (potential G hd hc y) = y := by
  have hf (i) : flux G (potential G hd hc y) i = G.jump (response G hd hc y) i / 2 := by
    have h₀ : G.weight i ≠ 0 := by linarith [G.weight_ge hd i]
    rw [flux, potential_mean G hd hc hr hy, potential_drop G hd hc hr hy, div_eq_iff h₀]
    ring
  have hz := G.poisson hd hc (z := duplicate y) (by rw [sum_duplicate, hy, mul_zero])
  have hs (i) : duplicate y (G.rev i) = duplicate y i := by simp [duplicate, hr]
  funext e
  have h := G.two_mul_residual hd hz hs (e,false)
  simp only [L, hf, ← Finset.sum_div]
  rw [pair_sum G hr _ (e,false)]
  exact (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr (h.symm.trans (mul_comm _ _))

omit hr in
private theorem raw_action (hy : ∑ e, y e = 0) (e : ι) :
    action (raw (G.fundamental hd hc)) y e = -2 * potential G hd hc y e := by
  let F := G.fundamental hd hc
  have hblock : (∑ b : Bool, response G hd hc y (e,b)) = ∑ j, block F e j * y j := by
    simp only [response, act, Fintype.sum_prod_type, duplicate, block, Finset.sum_mul, F]
    rw [Finset.sum_comm]
  have ha : action (raw F) y e =
      2 * diagonal F e * (∑ j, y j) - (∑ j, block F e j * y j) + y e := by
    simp [action, raw, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ite_mul, Finset.mul_sum]
  change action (raw F) y e = _
  rw [ha, hy, potential, hblock]
  ring

omit hr [DecidableEq V] in
private theorem symmetric_pair (F : Dart ι → Dart ι → ℝ) (x y : ι → ℝ) :
    2 * dot x (action (H F) y) =
      dot x (action (raw F) y) + dot y (action (raw F) x) := by
  have ht : dot y (action (raw F) x) = ∑ i, ∑ j, y j * (raw F j i * x i) := by
    simp only [dot, action, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [ht]
  simp only [dot, action, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold H
  ring

theorem pairing_potential (x : ι → ℝ) (hy : ∑ e, y e = 0) :
    2 * dot (laplacian G x) (potential G hd hc y) = dot x y := by
  rw [dot_comm, ← laplacian_symmetric G x (potential G hd hc y)]
  simp only [dot, laplacian, L_potential G hd hc hr hy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem reciprocal {x : ι → ℝ} (hx : ∑ e, x e = 0) (hy : ∑ e, y e = 0) :
    dot x (potential G hd hc y) = dot y (potential G hd hc x) := by
  have h := laplacian_symmetric G (potential G hd hc y) (potential G hd hc x)
  simp only [dot, laplacian, L_potential G hd hc hr hx, L_potential G hd hc hr hy] at h
  calc
    _ = 2 * ∑ e, potential G hd hc y e * (x e / 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring
    _ = _ := by
      rw [h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring

/-- The bilinear form of negative H on zero-sum directions is represented
by twice the edge potential, independently of the additive constant. -/
theorem bilinear {x : ι → ℝ} (hx : ∑ e, x e = 0) (hy : ∑ e, y e = 0) :
    -dot x (action (H (G.fundamental hd hc)) y) = 2 * dot x (potential G hd hc y) := by
  have hraw (a b : ι → ℝ) (hb : ∑ e, b e = 0) :
      dot a (action (raw (G.fundamental hd hc)) b) = -2 * dot a (potential G hd hc b) := by
    simp only [dot, raw_action G hd hc hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  have h := symmetric_pair (G.fundamental hd hc) x y
  rw [hraw x y hy, hraw y x hx, reciprocal G hd hc hr hx hy] at h
  rw [reciprocal G hd hc hr hx hy]
  linarith only [h]

theorem resistance_form (hy : ∑ e, y e = 0) :
    -form (H (G.fundamental hd hc)) y = 2 * dot y (potential G hd hc y) :=
  bilinear G hd hc hr hy hy

/-- Orthogonal compression of negative H to the hyperplane of fixed total length. -/
def curvature (y : ι → ℝ) (e : ι) : ℝ :=
  (∑ j, action (H (G.fundamental hd hc)) y j) / (Fintype.card ι : ℝ) -
    action (H (G.fundamental hd hc)) y e

omit hr in
theorem sum_curvature (y : ι → ℝ) : ∑ e, curvature G hd hc y e = 0 := by
  by_cases hn : Nonempty ι
  · have hn' : (Fintype.card ι : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hn) : (0 : ℝ) < _).ne'
    unfold curvature
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      mul_div_cancel₀ _ hn', sub_self]
  · exact Finset.sum_eq_zero fun i _ => (hn ⟨i⟩).elim

omit hr in
theorem dot_curvature {x : ι → ℝ} (hx : ∑ e, x e = 0) (y : ι → ℝ) :
    dot x (curvature G hd hc y) = -dot x (action (H (G.fundamental hd hc)) y) := by
  simp only [dot, curvature, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx,
    zero_mul, zero_sub]

omit hr [DecidableEq V] [DecidableEq ι] in
private theorem separate {x y : ι → ℝ}
    (h : dot (fun e => x e - y e) x = dot (fun e => x e - y e) y) : x = y := by
  have hs : (∑ e, (x e - y e)^2) = 0 := by
    unfold dot at h
    simp only [pow_two, mul_sub, Finset.sum_sub_distrib, h, sub_self]
  funext e
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hs e (Finset.mem_univ e)))

/-- The local weighted line-graph Laplacian inverts the compressed curvature. -/
theorem laplacian_curvature (hy : ∑ e, y e = 0) :
    laplacian G (curvature G hd hc y) = y := by
  apply separate
  rw [laplacian_symmetric, dot_comm, dot_curvature G hd hc (sum_laplacian G _),
    bilinear G hd hc hr (sum_laplacian G _) hy, pairing_potential G hd hc hr _ hy]

theorem curvature_laplacian (hy : ∑ e, y e = 0) :
    curvature G hd hc (laplacian G y) = y := by
  let x := fun e => curvature G hd hc (laplacian G y) e - y e
  have hx : ∑ e, x e = 0 := by
    simp only [x, Finset.sum_sub_distrib, sum_curvature, hy, sub_self]
  apply separate
  change dot x (curvature G hd hc (laplacian G y)) = dot x y
  rw [dot_curvature G hd hc hx, dot_symmetry (symmetric _) x,
    ← dot_curvature G hd hc (sum_laplacian G y), dot_comm, ← laplacian_symmetric G y,
    laplacian_curvature G hd hc hr hx, dot_comm]

omit hr in
theorem sum_potential (hy : ∑ e, y e = 0) :
    ∑ e, potential G hd hc y e = 0 := by
  have hz : ∑ i, duplicate y i = 0 := by rw [sum_duplicate, hy, mul_zero]
  have hu : ∑ i, response G hd hc y i = 0 := by
    by_cases hn : Nonempty (Dart ι)
    · obtain ⟨i⟩ := hn
      have hq : (Fintype.card (Dart ι) : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩) : (0 : ℝ) < _).ne'
      have hf := G.isFundamental hd hc (fun _ => 1) (fun _ => Nat.one_pos) (duplicate y) i
      change response G hd hc y i - act G.kernel (response G hd hc y) i +
        (∑ j, response G hd hc y j) / (Fintype.card (Dart ι) : ℝ) = duplicate y i at hf
      rw [G.kernel_act] at hf
      have hp := G.poisson hd hc hz i
      change duplicate y i = response G hd hc y i - G.transition (response G hd hc y) i at hp
      rw [← hp, add_eq_left] at hf
      exact (div_eq_zero_iff.mp hf).resolve_right hq
    · exact Finset.sum_eq_zero fun i _ => (hn ⟨i⟩).elim
  unfold potential
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Fintype.sum_prod_type (response G hd hc y),
    hu, hy, sub_self, zero_div]

/-- The fundamental matrix chooses the zero-mean potential itself. -/
theorem curvature_potential (hy : ∑ e, y e = 0) :
    curvature G hd hc y = fun e => 2 * potential G hd hc y e := by
  let x := fun e => curvature G hd hc y e - 2 * potential G hd hc y e
  have hx : ∑ e, x e = 0 := by
    simp only [x, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_curvature,
      sum_potential G hd hc hy, mul_zero, sub_self]
  apply separate
  change dot x (curvature G hd hc y) = dot x (fun e => 2 * potential G hd hc y e)
  rw [dot_curvature G hd hc hx, bilinear G hd hc hr hx hy]
  unfold dot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The zero-mean solution of the local Poisson problem is unique. -/
theorem unique_solution (hy : ∑ e, y e = 0) {w : ι → ℝ} (hw : ∑ e, w e = 0) :
    laplacian G w = y ↔ w = curvature G hd hc y := by
  constructor
  · rintro rfl
    exact (curvature_laplacian G hd hc hr hw).symm
  · rintro rfl
    exact laplacian_curvature G hd hc hr hy


end Kemeny.Resistance
end ResistanceSource

noncomputable section TransferSource
/-!
# Unit transfer away from a bridge

The algebraic hypotheses separate a light side S from the other indices.
The distance gap is exact outside S. Inside S the triangle inequality
supplies the lower bound. Only the two specified rows enter the gain,
and h may be signed.
-/

namespace Kemeny.Transfer

open Offsets

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]

def direction [One K] [Zero K] [Sub K] (e f i : ι) : K :=
  (if i = f then 1 else 0) - (if i = e then 1 else 0)

def move [AddCommGroup K] [One K] (x : ι → K) (e f i : ι) : K :=
  x i + direction e f i

theorem sum_move [AddCommGroup K] [One K] (x : ι → K) (e f : ι) :
    (∑ i, move x e f i) = ∑ i, x i := by
  simp [move, direction, Finset.sum_add_distrib, Finset.sum_sub_distrib]

omit [Fintype ι] in
theorem move_of_ne [AddCommGroup K] [One K] (x : ι → K) {e f i : ι}
    (he : i ≠ e) (hf : i ≠ f) : move x e f i = x i := by
  simp [move, direction, he, hf]

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The total mass in the linear term is always taken from the argument. -/
def Q (h : ι → K) (R : ι → ι → K) (x : ι → K) : K :=
  (∑ i, x i) * dot h x + form R x / 2

variable {R : ι → ι → K} {h x : ι → K} {e f : ι}
variable (hsym : ∀ i j, R i j = R j i) (hdiag : ∀ i, R i i = 0)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem dot_direction (y : ι → K) (e f : ι) :
    dot (direction e f) y = y f - y e := by
  simp [dot, direction, sub_mul, Finset.sum_sub_distrib, ite_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem dot_move (h x : ι → K) (e f : ι) :
    dot h (move x e f) = dot h x + (h f - h e) := by
  simp [dot, move, direction, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_ite]

include hsym hdiag

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem form_direction (e f : ι) :
    form R (direction e f) = -2 * R f e := by
  rw [form, dot_direction]
  simp [action, direction, mul_sub, Finset.sum_sub_distrib, mul_ite, hdiag, hsym e f]
  ring

/-- The quadratic cost of moving a unit is exactly R f e. -/
theorem gain (h x : ι → K) (e f : ι) :
    Q h R (move x e f) - Q h R x =
      (∑ j, x j) * (h f - h e) + (∑ j, (R f j - R e j) * x j) - R f e := by
  have he : form R (move x e f) =
      form R x + 2 * dot (direction e f) (action R x) - 2 * R f e := by
    have hf := form_expand hsym x (direction e f) 1
    simp only [one_mul, mul_one, one_pow, form_direction hsym hdiag] at hf
    unfold move
    rw [hf]
    ring
  rw [Q, Q, sum_move, dot_move, he, dot_direction]
  simp only [action, sub_mul, Finset.sum_sub_distrib]
  ring

variable {S : Finset ι}
variable (hout : ∀ j, j ∉ S → R f j - R e j = R f e)
variable (hin : ∀ j ∈ S, -R f e ≤ R f j - R e j)

include hout in
/-- The exact remainder is supported entirely on S. -/
theorem gain_remainder (h x : ι → K) :
    Q h R (move x e f) - Q h R x =
      (∑ j, x j) * (h f - h e) + ((∑ j, x j) - 2 * (∑ j ∈ S, x j) - 1) * R f e +
        ∑ j ∈ S, ((R f j - R e j) + R f e) * x j := by
  let t := fun j => ((R f j - R e j) - R f e) * x j
  have he : ∑ j ∈ S, t j = ∑ j, t j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    simp [t, hout j hj]
  unfold t at he
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at he
  rw [gain hsym hdiag]
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  linarith only [he]

include hout hin in
theorem gain_bound (h : ι → K) (hx : ∀ i, 0 ≤ x i) :
    (∑ j, x j) * (h f - h e) + ((∑ j, x j) - 2 * (∑ j ∈ S, x j) - 1) * R f e ≤
      Q h R (move x e f) - Q h R x := by
  rw [gain_remainder hsym hdiag hout]
  apply le_add_of_nonneg_right
  refine Finset.sum_nonneg fun j hj => mul_nonneg ?_ (hx j)
  linarith only [hin j hj]

omit hsym hdiag [DecidableEq ι] in
theorem bound_pos (hx : ∀ i, 0 ≤ x i) (he : 2 ≤ x e)
    (hside : (∑ j ∈ S, x j) ≤ ((∑ j, x j) - x e) / 2)
    (hh : h e ≤ h f) (hpos : 0 < R f e) :
    0 < (∑ j, x j) * (h f - h e) + ((∑ j, x j) - 2 * (∑ j ∈ S, x j) - 1) * R f e := by
  have hm := Finset.sum_nonneg (s := Finset.univ) fun j _ => hx j
  refine add_pos_of_nonneg_of_pos (mul_nonneg hm (sub_nonneg.mpr hh)) (mul_pos ?_ hpos)
  linarith only [he, hside]

include hout hin in
/-- A strict gain for a unit transfer over a linearly ordered field. -/
theorem transfer_gain (hx : ∀ i, 0 ≤ x i) (he : 2 ≤ x e)
    (hside : (∑ j ∈ S, x j) ≤ ((∑ j, x j) - x e) / 2)
    (hh : h e ≤ h f) (hpos : 0 < R f e) :
    let m := ∑ j, x j
    let s := ∑ j ∈ S, x j
    0 < m * (h f - h e) + (m - 2 * s - 1) * R f e ∧
      m * (h f - h e) + (m - 2 * s - 1) * R f e ≤ Q h R (move x e f) - Q h R x :=
  ⟨bound_pos hx he hside hh hpos, gain_bound hsym hdiag hout hin h hx⟩

include hout hin in
/-- The integer transfer is feasible for nonnegative lengths, preserves
mass, and keeps every previously positive length positive. -/
theorem transfer_nat (x : ι → ℕ) (heS : e ∉ S) (hfS : f ∈ S) (he : 2 ≤ x e)
    (hside : 2 * (∑ j ∈ S, x j) + x e ≤ ∑ j, x j) (hh : h e ≤ h f) (hpos : 0 < R f e) :
    let m : K := ↑(∑ j, x j)
    let s : K := ↑(∑ j ∈ S, x j)
    ∃ y : ι → ℕ,
      (∑ j, y j) = (∑ j, x j) ∧ y e = x e - 1 ∧ y f = x f + 1 ∧
      (∀ i, i ≠ e → i ≠ f → y i = x i) ∧ (∀ i, 0 < x i → 0 < y i) ∧
      0 < m * (h f - h e) + (m - 2 * s - 1) * R f e ∧
      m * (h f - h e) + (m - 2 * s - 1) * R f e ≤
        Q h R (fun i => (y i : K)) - Q h R (fun i => (x i : K)) := by
  have hef : e ≠ f := fun h => heS (h.symm ▸ hfS)
  let y : ι → ℕ := fun i => if i = e then x i - 1 else if i = f then x i + 1 else x i
  let a : ι → K := fun i => x i
  have hy : (fun i => (y i : K)) = move a e f := by
    funext i
    by_cases hi : i = e
    · subst i
      simp [move, direction, a, y, hef, Nat.cast_sub (show 1 ≤ x e by omega), sub_eq_add_neg]
    · by_cases hj : i = f
      · simp [move, direction, a, y, hj, hef.symm]
      · simp [move, direction, a, y, hi, hj]
  have hm : ∑ i, y i = ∑ i, x i := by
    have hsum : (∑ i, (y i : K)) = ∑ i, (x i : K) :=
      (congrArg (fun u : ι → K => ∑ i, u i) hy).trans (sum_move a e f)
    rw [← Nat.cast_sum, ← Nat.cast_sum] at hsum
    exact Nat.cast_injective (R := K) hsum
  have hside' : (∑ i ∈ S, a i) ≤ ((∑ i, a i) - a e) / 2 := by
    have h₁ : 2 * (∑ i ∈ S, a i) + a e ≤ ∑ i, a i := by
      unfold a
      exact_mod_cast hside
    linarith only [h₁]
  have he' : 2 ≤ a e := by unfold a; exact_mod_cast he
  have hgain := transfer_gain hsym hdiag hout hin (x := a)
    (fun i => Nat.cast_nonneg _) he' hside' hh hpos
  intro m s
  refine ⟨y, hm, by simp [y], by simp [y, hef.symm], ?_, ?_, ?_⟩
  · intro i hi hj
    simp [y, hi, hj]
  · intro i hxi
    by_cases hi : i = e
    · subst i
      simp only [y, ite_true]
      omega
    · unfold y
      split_ifs <;> omega
  · rw [hy]
    simpa only [m, s, Nat.cast_sum, a] using hgain

omit hsym hdiag

omit [DecidableEq ι] in
/-- Quadratic representation compatible with the edge matrix of the
fixed-core optimization theorems. -/
theorem Q_eq_form {H : ι → ι → K}
    (hrep : ∀ i j, 2 * H i j = h i + h j + R i j) (x : ι → K) :
    Q h R x = form H x := by
  have hrow (i : ι) : 2 * action H x i =
      h i * (∑ j, x j) + dot h x + action R x i := by
    unfold action dot
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, hrep]
    ring
  have hsum : 2 * form H x =
      dot h x * (∑ j, x j) + (∑ j, x j) * dot h x + form R x := by
    unfold form dot
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he := congrArg (fun t => x i * t) (hrow i)
    unfold dot at he
    linarith only [he]
  unfold Q
  linarith only [hsum]

include hsym hdiag hout hin in
theorem form_gain {H : ι → ι → K}
    (hrep : ∀ i j, 2 * H i j = h i + h j + R i j)
    (hx : ∀ i, 0 ≤ x i) (he : 2 ≤ x e)
    (hside : (∑ j ∈ S, x j) ≤ ((∑ j, x j) - x e) / 2)
    (hh : h e ≤ h f) (hpos : 0 < R f e) :
    form H x < form H (move x e f) := by
  obtain ⟨hp, hl⟩ := transfer_gain hsym hdiag hout hin hx he hside hh hpos
  rw [← Q_eq_form hrep, ← Q_eq_form hrep]
  exact sub_pos.mp (hp.trans_le hl)

include hsym hdiag hout hin in
/-- If the lower bound at the donor index is one, an optimal length
cannot exceed one whenever the light-side assumptions hold at that point. -/
theorem maximizing_donor {H : ι → ι → K}
    (hrep : ∀ i j, 2 * H i j = h i + h j + R i j)
    {b l : ι → ℤ} {m : ℕ} (hmax : maximizes H b m l) (hb : ∀ i, 0 ≤ b i)
    (hbe : b e = 1) (heS : e ∉ S) (hfS : f ∈ S)
    (hside : 2 * (∑ i ∈ S, l i) + l e ≤ (m : ℤ)) (hh : h e ≤ h f) (hpos : 0 < R f e) :
    l e = 1 := by
  have hef : e ≠ f := fun h => heS (h.symm ▸ hfS)
  have hel := hmax.1.2 e
  by_contra hne
  have he : 2 ≤ l e := by omega
  have hadm : admissible b m (move l e f) := by
    refine ⟨(sum_move l e f).trans hmax.1.1, ?_⟩
    intro i
    by_cases hi : i = e
    · subst i
      simp only [move, direction, ite_true, ite_eq_right hef, hbe]
      omega
    · have hlo := hmax.1.2 i
      simp only [move, direction, ite_eq_right hi]
      split <;> omega
  have heq : (liftInt (move l e f) : ι → K) = move (liftInt l) e f := by
    funext i
    unfold liftInt move direction
    split_ifs <;> push_cast <;> ring
  have hx (i) : (0 : K) ≤ liftInt l i := by
    unfold liftInt
    exact_mod_cast ((hb i).trans (hmax.1.2 i))
  have he' : (2 : K) ≤ liftInt l e := by unfold liftInt; exact_mod_cast he
  have hside' : (∑ i ∈ S, (liftInt l i : K)) ≤ ((∑ i, liftInt l i) - liftInt l e) / 2 := by
    have haux : 2 * (∑ i ∈ S, (liftInt l i : K)) + liftInt l e ≤ ∑ i, liftInt l i := by
      unfold liftInt
      rw [← Int.cast_sum, ← Int.cast_sum, hmax.1.1]
      exact_mod_cast hside
    linarith only [haux]
  have hle := hmax.2 _ hadm
  rw [heq] at hle
  exact (not_lt_of_ge hle) (form_gain hsym hdiag hout hin hrep hx he' hside' hh hpos)


end Kemeny.Transfer
end TransferSource

noncomputable section ReductionSource
/- Join the two physical networks to the full, uncentered objective. -/

namespace Kemeny.Reduction
open Doubling Offsets Resistance

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
variable (G : DartGraph (Dart ι) V) (hd : G.MinThree) (hc : G.Connected)
  (hr : ∀ i, (G.rev i).1 = i.1)

def inject (e f i : ι) : ℝ := (if i=e then 1 else 0) - (if i=f then 1 else 0)

def EdgeOhms (e f : ι) (r : ℝ) : Prop :=
  ∃ w, (∑ i, w i) = 0 ∧ laplacian G w = inject e f ∧ r = w e - w f

omit [DecidableEq V] in
theorem balanced (e f : ι) : ∑ i, inject e f i = 0 := by
  simp [inject, Finset.sum_sub_distrib]

include hd hc hr in
theorem edge_exists (e f : ι) : ∃ r, EdgeOhms G e f r :=
  ⟨_, _, sum_curvature G hd hc (inject e f),
    laplacian_curvature G hd hc hr (balanced e f), rfl⟩

include hd hc hr in
theorem edge_value {e f : ι} {r : ℝ} (he : EdgeOhms G e f r) :
    let M := H (G.fundamental hd hc)
    r = 2*M e f - M e e - M f f := by
  obtain ⟨w, hw, hl, rfl⟩ := he
  have h := dot_curvature G hd hc (balanced e f) (inject e f)
  rw [← (unique_solution G hd hc hr (balanced e f) hw).mp hl] at h
  simp only [dot, action, inject, mul_sub, sub_mul, mul_ite, ite_mul, zero_mul,
    mul_zero, mul_one, one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h
  dsimp
  linarith only [h, symmetric (G.fundamental hd hc) e f]

omit [DecidableEq ι] [DecidableEq V] in
theorem sum_identity (M R : ι → ι → ℝ) (h x : ι → ℝ)
    (he : ∀ i j, 2*M i j = h i + h j + R i j) :
    form M x = Transfer.Q h R x := by
  have hrow (i) : 2 * action M x i =
      h i * ∑ j, x j + dot h x + action R x i := by
    unfold action dot
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, he]
    ring
  have hh : 2 * form M x = dot h x * (∑ j,x j) + (∑ j,x j) * dot h x + form R x := by
    change 2 * ∑ i, x i * action M x i =
      (∑ i, h i*x i) * _ + _ + ∑ i, x i * action R x i
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm, hrow]
    ring
  unfold Transfer.Q
  linarith only [hh]

include hr in
theorem full_form :
    ∃ (rv : ι → ℝ) (R : ι → ι → ℝ),
      (∀ e, EffectiveResistance G e (rv e)) ∧
      (∀ e f, EdgeOhms G e f (R e f)) ∧
      let h := fun e => 2 + 1 / resistance G (e,false) - rv e / resistance G (e,false)^2
      let M := H (G.fundamental hd hc)
      (∀ e f, M e f = (h e + h f + R e f)/2) ∧
      (∀ x, form M x = Transfer.Q h R x) := by
  choose rv hv using fun e => (effective_exists_unique G hd hc hr e).exists
  choose R hR using edge_exists G hd hc hr
  refine ⟨rv,R,hv,hR,?_⟩
  intro h M
  have hdiag (e) : M e e = h e := diag_resistance G hd hc hr (hv e)
  have hentry (e f) : 2*M e f = h e + h f + R e f := by
    rw [← hdiag, ← hdiag, edge_value G hd hc hr (hR e f)]
    unfold M
    ring
  refine ⟨fun e f => ?_, fun x => sum_identity M R h x hentry⟩
  linarith only [hentry e f]

end Kemeny.Reduction
end ReductionSource

noncomputable section ObstacleSource
/-!
# Finite weighted Laplacian obstacle problem

The conductances are symmetric and nonnegative. Connectivity is stated by
positive edges crossing all nontrivial cuts. The algorithm removes the full
negative set at each step and solves a principal Dirichlet system.
-/

namespace Kemeny.Obstacle

variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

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

def L (u : ι → K) (i : ι) : K := ∑ j, D.w i j * (u i - u j)

def p (u : ι → K) (i : ι) : K := D.a i + D.L u i

omit [IsStrictOrderedRing K] in
theorem L_add (u v : ι → K) (t : K) (i : ι) :
    D.L (fun j => u j + t * v j) i = D.L u i + t * D.L v i := by
  unfold L
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [IsStrictOrderedRing K] in
theorem L_sub (u v : ι → K) (i : ι) :
    D.L (fun j => u j - v j) i = D.L u i - D.L v i := by
  unfold L
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sum_p (u : ι → K) : ∑ i, D.p u i = 1 := by
  have he : ∑ i, D.L u i = -(∑ i, D.L u i) := by
    unfold L
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [D.symm j i]
    ring
  unfold p
  rw [Finset.sum_add_distrib, D.mass]
  linarith only [he]

/-- A negative minimum on a proper Dirichlet domain would force a strictly
negative Laplacian at a vertex of the minimum plateau. -/
theorem maximum_principle {s : Finset ι} (hs : s ≠ Finset.univ) {u : ι → K}
    (hout : ∀ i, i ∉ s → 0 ≤ u i) (hin : ∀ i ∈ s, 0 ≤ D.L u i) :
    ∀ i, 0 ≤ u i := by
  classical
  intro i
  by_contra! hneg
  obtain ⟨r, hr, hmin⟩ := Finset.univ.exists_min_image u ⟨i, Finset.mem_univ _⟩
  have hrneg := (hmin i (Finset.mem_univ _)).trans_lt hneg
  let t := Finset.univ.filter fun j => u j = u r
  have hsub : t ⊆ s := by
    intro j hj
    by_contra h
    exact (not_lt_of_ge (hout j h)) ((Finset.mem_filter.mp hj).2.trans_lt hrneg)
  have ht : t ≠ Finset.univ := by
    intro he
    rw [he] at hsub
    exact hs (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
  obtain ⟨j, hj, k, hk, hpos⟩ := D.connected t ⟨r, Finset.mem_filter.mpr ⟨hr, rfl⟩⟩ ht
  have hjr := (Finset.mem_filter.mp hj).2
  have hlt : u j < u k := hjr.trans_lt (lt_of_le_of_ne (hmin k (Finset.mem_univ _))
    (fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)))
  have hbad : D.L u j < 0 := by
    apply Finset.sum_neg'
    · intro l hl
      exact mul_nonpos_of_nonneg_of_nonpos (D.nonneg _ _)
        (sub_nonpos.mpr (hjr.trans_le (hmin l hl)))
    · exact ⟨k, Finset.mem_univ _, mul_neg_of_pos_of_neg hpos (sub_neg.mpr hlt)⟩
  exact (not_lt_of_ge (hin j (hsub hj))) hbad

/-- Solve every proper principal Dirichlet problem by extending an existing
solution with a harmonic column. The maximum principle certifies each pivot. -/
theorem dirichlet (s : Finset ι) (hs : s ≠ Finset.univ) (f : ι → K) :
    ∃ u : ι → K, (∀ i, i ∉ s → u i = 0) ∧ ∀ i ∈ s, D.L u i = f i := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    have hs' : s ≠ Finset.univ := fun h => ha (h.symm ▸ Finset.mem_univ a)
    obtain ⟨u, hu, hLu⟩ := ih hs' f
    let e : ι → K := fun i => if i = a then 1 else 0
    obtain ⟨v, hv, hLv⟩ := ih hs' (D.L e)
    let z := fun i => e i - v i
    have hza : z a = 1 := by simp [z, e, hv a ha]
    have hLz (i) (hi : i ∈ s) : D.L z i = 0 := by
      rw [show z = (fun j => e j - v j) from rfl, L_sub, hLv i hi, sub_self]
    have hout (i) (hi : i ∉ insert a s) : z i = 0 := by
      have h := not_or.mp (mt Finset.mem_insert.mpr hi)
      simp [z, e, h.1, hv i h.2]
    have hpivot : 0 < D.L z a := by
      by_contra! hn
      have hmp := D.maximum_principle (u := fun i => 0 - z i) hs
        (fun i hi => by rw [hout i hi, sub_zero]) (by
          intro i hi
          rw [L_sub, show D.L (fun _ => 0) i = 0 by simp [L]]
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact sub_nonneg.mpr hn
          · rw [hLz i hi, sub_zero])
      have h := hmp a
      rw [hza] at h
      linarith
    let c := (f a - D.L u a) / D.L z a
    refine ⟨fun i => u i + c * z i, ?_, ?_⟩
    · intro i hi
      dsimp only
      rw [hu i (fun h => hi (Finset.mem_insert_of_mem h)), hout i hi, mul_zero, add_zero]
    · intro i hi
      rw [L_add]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · unfold c
        rw [div_mul_cancel₀ _ hpivot.ne', add_sub_cancel]
      · rw [hLu i hi, hLz i hi, mul_zero, add_zero]

/-- Each iterate satisfies the principal equations on its deleted set
and zero boundary conditions on the complement. -/
structure State where
  removed : Finset ι
  u : ι → K
  outside : ∀ i, i ∉ removed → u i = 0
  inside : ∀ i ∈ removed, D.p u i = 0

def initial : D.State where
  removed := ∅
  u := 0
  outside _ _ := rfl
  inside := by simp

variable {D} (S : D.State)

theorem has_positive (D : Data ι K) (u : ι → K) : ∃ i, 0 < D.p u i := by
  by_contra! hn
  have h := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hn i)
  rw [D.sum_p] at h
  exact not_le_of_gt zero_lt_one h

namespace State

noncomputable def enlarged : Finset ι := by
  classical
  exact Finset.univ.filter fun i => i ∈ S.removed ∨ D.p S.u i < 0

omit [IsStrictOrderedRing K] in
theorem mem_enlarged (i : ι) : i ∈ S.enlarged ↔ i ∈ S.removed ∨ D.p S.u i < 0 := by
  classical
  simp [enlarged]

omit [IsStrictOrderedRing K] in
theorem subset : S.removed ⊆ S.enlarged :=
  fun i hi => (S.mem_enlarged i).mpr (Or.inl hi)

theorem proper : S.enlarged ≠ Finset.univ := by
  obtain ⟨i, hi⟩ := D.has_positive S.u
  intro he
  have he' := (S.mem_enlarged i).mp (he.symm ▸ Finset.mem_univ i)
  exact he'.elim (fun h => hi.ne' (S.inside i h)) (not_lt_of_ge hi.le)

/-- All negative coordinates are included simultaneously. -/
noncomputable def step : D.State where
  removed := S.enlarged
  u := (D.dirichlet S.enlarged S.proper (fun i => -D.a i)).choose
  outside := (D.dirichlet S.enlarged S.proper (fun i => -D.a i)).choose_spec.1
  inside i hi := by
    rw [p, (D.dirichlet S.enlarged S.proper (fun i => -D.a i)).choose_spec.2 i hi, add_neg_cancel]

theorem step_mem (i : ι) :
    i ∈ S.step.removed ↔ i ∈ S.removed ∨ D.p S.u i < 0 := S.mem_enlarged i

theorem step_inside (i : ι) (hi : i ∈ S.step.removed) :
    D.L (fun j => S.step.u j - S.u j) i = -D.p S.u i := by
  rw [L_sub]
  have h := S.step.inside i hi
  unfold p at h ⊢
  linarith only [h]

theorem step_mono (i : ι) : S.u i ≤ S.step.u i := by
  apply sub_nonneg.mp
  refine D.maximum_principle (u := fun j => S.step.u j - S.u j) S.proper ?_ ?_ i
  · intro j hj
    exact sub_nonneg.mpr ((S.outside j (fun h => hj (S.subset h))).trans (S.step.outside j hj).symm).le
  · intro j hj
    rw [S.step_inside j hj]
    rcases (S.mem_enlarged j).mp hj with h | h
    · rw [S.inside j h, neg_zero]
    · exact neg_nonneg.mpr h.le

theorem step_outside (i : ι) (hi : i ∉ S.step.removed) :
    D.p S.step.u i ≤ D.p S.u i := by
  have ho := S.outside i (fun h => hi (S.subset h))
  unfold p L
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j _
  rw [S.step.outside i hi, ho]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (S.step_mono j) _) (D.nonneg i j)

theorem step_strict (i : ι) (hi : D.p S.u i < 0) : S.u i < S.step.u i := by
  apply lt_of_le_of_ne (S.step_mono i)
  intro he
  have hzero := S.step.inside i ((S.step_mem i).mpr (Or.inr hi))
  have hle : D.p S.step.u i ≤ D.p S.u i := by
    unfold p L
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro j _
    rw [he]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (S.step_mono j) _) (D.nonneg i j)
  exact (not_lt_of_ge (hzero.ge.trans hle)) hi

theorem card_lt : S.removed.card < Fintype.card ι := by
  have h := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr S.proper)
  rw [Finset.card_univ] at h
  exact (Finset.card_le_card S.subset).trans_lt h

theorem grows (h : ¬ ∀ i, 0 ≤ D.p S.u i) : S.removed.card < S.step.removed.card := by
  have ht : S.removed ⊂ S.enlarged := by
    apply (Finset.ssubset_iff_of_subset S.subset).mpr
    by_contra hn
    apply h
    intro i
    apply le_of_not_gt
    intro hi
    exact hn ⟨i, (S.mem_enlarged i).mpr (Or.inr hi),
      fun hmem => hi.ne (S.inside i hmem)⟩
  exact Finset.card_lt_card ht

end State

variable (D)

noncomputable def run : ℕ → D.State
  | 0 => D.initial
  | n + 1 => (run n).step

theorem monotone (n : ℕ) (i : ι) : (D.run n).u i ≤ (D.run (n + 1)).u i :=
  (D.run n).step_mono i

theorem persistent {n m : ℕ} (hnm : n ≤ m) : (D.run n).removed ⊆ (D.run m).removed := by
  induction m, hnm using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ m _ ih => exact ih.trans (D.run m).subset

theorem permanently_zero {i : ι} {n m : ℕ} (hi : D.p (D.run n).u i < 0) (hnm : n < m) :
    D.p (D.run m).u i = 0 :=
  (D.run m).inside i (D.persistent (n := n + 1) hnm (((D.run n).step_mem i).mpr (Or.inr hi)))

theorem nonnegative (n : ℕ) (i : ι) : 0 ≤ (D.run n).u i := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (D.monotone n i)

theorem support (n : ℕ) (i : ι) : i ∈ (D.run n).removed ↔ 0 < (D.run n).u i := by
  constructor
  · induction n with
    | zero => simp [run, initial]
    | succ n ih =>
      intro hi
      rcases ((D.run n).step_mem i).mp hi with h | h
      · exact (ih h).trans_le (D.monotone n i)
      · exact (D.nonnegative n i).trans_lt ((D.run n).step_strict i h)
  · intro hi
    by_contra hn
    exact hi.ne' ((D.run n).outside i hn)

def Solves (u : ι → K) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ D.p u i) ∧ ∀ i, u i * D.p u i = 0

theorem solves_iff (n : ℕ) : D.Solves (D.run n).u ↔ ∀ i, 0 ≤ D.p (D.run n).u i := by
  refine ⟨fun h => h.2.1, fun h => ⟨D.nonnegative n, h, ?_⟩⟩
  intro i
  by_cases hi : i ∈ (D.run n).removed
  · rw [(D.run n).inside i hi, mul_zero]
  · rw [(D.run n).outside i hi, zero_mul]

/-- Starting from zero, the first successful test occurs after at most
cardinality minus one principal solves. A positive residual survives every step. -/
theorem termination :
    ∃ n ≤ Fintype.card ι - 1, D.Solves (D.run n).u ∧
      ∀ j < n, ∃ i, D.p (D.run j).u i < 0 := by
  classical
  have hex : ∃ n, n < Fintype.card ι ∧ D.Solves (D.run n).u := by
    by_contra hn
    have hcard (n : ℕ) (hn' : n ≤ Fintype.card ι) : n ≤ (D.run n).removed.card := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have hbad : ¬ ∀ i, 0 ≤ D.p (D.run n).u i :=
          fun h => hn ⟨n, hn', (D.solves_iff n).mpr h⟩
        exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hn')).trans_lt ((D.run n).grows hbad))
    exact (not_lt_of_ge (hcard _ le_rfl)) (D.run _).card_lt
  have hn := Nat.find_spec hex
  refine ⟨Nat.find hex, Nat.le_sub_one_of_lt hn.1, hn.2, ?_⟩
  intro j hj
  by_contra! h
  exact Nat.find_min hex hj ⟨hj.trans hn.1, (D.solves_iff j).mpr h⟩

/-- A strict increase in the removed set occurs at every unsuccessful test.
Thus the first termination time is bounded by the size of its final support. -/
theorem support_bound {n : ℕ} (h : ∀ j < n, ∃ i, D.p (D.run j).u i < 0) :
    n ≤ (D.run n).removed.card := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨i, hi⟩ := h n (Nat.lt_succ_self n)
    have hbad : ¬∀ j, 0 ≤ D.p (D.run n).u j := fun h' => (not_lt_of_ge (h' i)) hi
    have hprev := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    exact Nat.succ_le_of_lt (hprev.trans_lt ((D.run n).grows hbad))

/-- Positive final mass can occur only at vertices of positive initial mass. -/
theorem surviving_mass {u : ι → K} (hu : D.Solves u) (i : ι) (hi : 0 < D.p u i) :
    D.p u i ≤ D.a i := by
  have hz := (mul_eq_zero.mp (hu.2.2 i)).resolve_right hi.ne'
  apply add_le_of_nonpos_right
  apply Finset.sum_nonpos
  intro j _
  rw [hz]
  exact mul_nonpos_of_nonneg_of_nonpos (D.nonneg i j) (sub_nonpos.mpr (hu.1 j))

/-- Every proper Dirichlet block is order preserving under inversion. -/
theorem dirichlet_compare {s : Finset ι} (hs : s ≠ Finset.univ) {u v : ι → K}
    (hb : ∀ i, i ∉ s → u i ≤ v i) (hf : ∀ i ∈ s, D.L u i ≤ D.L v i) :
    ∀ i, u i ≤ v i := by
  intro i
  apply sub_nonneg.mp
  refine D.maximum_principle (u := fun j => v j - u j) hs
    (fun j hj => sub_nonneg.mpr (hb j hj)) ?_ i
  intro j hj
  rw [L_sub]
  exact sub_nonneg.mpr (hf j hj)

theorem dirichlet_unique {s : Finset ι} (hs : s ≠ Finset.univ) {u v : ι → K}
    (hb : ∀ i, i ∉ s → u i = v i) (hf : ∀ i ∈ s, D.L u i = D.L v i) : u = v := by
  funext i
  exact le_antisymm
    (D.dirichlet_compare hs (fun j hj => (hb j hj).le) (fun j hj => (hf j hj).le) i)
    (D.dirichlet_compare hs (fun j hj => (hb j hj).ge) (fun j hj => (hf j hj).ge) i)

/-- Each potential is below every nonnegative supersolution. -/
theorem dominated (S : D.State) {v : ι → K} (hv : ∀ i, 0 ≤ v i)
    (hp : ∀ i, 0 ≤ D.p v i) : ∀ i, S.u i ≤ v i := by
  have hproper : S.removed ≠ Finset.univ := by
    intro h
    have hlt := S.card_lt
    rw [h, Finset.card_univ] at hlt
    exact (lt_irrefl _) hlt
  apply D.dirichlet_compare hproper
  · intro i hi
    exact (S.outside i hi).trans_le (hv i)
  · intro i hi
    have h := S.inside i hi
    have h' := hp i
    unfold p at h h'
    linarith only [h, h']

/-- The obstacle solution is the least nonnegative supersolution. -/
theorem least {u v : ι → K} (hu : D.Solves u) (hv : ∀ i, 0 ≤ v i)
    (hp : ∀ i, 0 ≤ D.p v i) : ∀ i, u i ≤ v i := by
  classical
  let S : D.State := {
    removed := Finset.univ.filter fun i => 0 < u i
    u := u
    outside := fun i hi => le_antisymm
      (le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (hu.1 i)
    inside := fun i hi =>
      (mul_eq_zero.mp (hu.2.2 i)).resolve_left (Finset.mem_filter.mp hi).2.ne' }
  exact D.dominated S hv hp

theorem unique {u v : ι → K} (hu : D.Solves u) (hv : D.Solves v) : u = v :=
  funext fun i => le_antisymm (D.least hu hv.1 hv.2.1 i) (D.least hv hu.1 hu.2.1 i)

theorem stationary {n m : ℕ} (hn : D.Solves (D.run n).u) (hnm : n ≤ m) :
    (D.run m).u = (D.run n).u := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    funext i
    exact le_antisymm (D.dominated _ hn.1 hn.2.1 i)
      ((congrFun ih i).ge.trans (D.monotone m i))

/-- A fixed iteration budget suffices, independently of all weights. -/
theorem terminal :
    D.Solves (D.run (Fintype.card ι - 1)).u ∧
    ∀ v, D.Solves v → v = (D.run (Fintype.card ι - 1)).u := by
  obtain ⟨n, hn, h, _⟩ := D.termination
  rw [D.stationary h hn]
  exact ⟨h, fun _ hv => D.unique hv h⟩

/-! ## Comparison for unnormalized loads

The Laplacian uses only D.w. The two loads f and g below are independent
of the reference load D.a and need not have the same total mass.
-/

structure Pair (f u p : ι → K) : Prop where
  potential : ∀ i, 0 ≤ u i
  residual : ∀ i, 0 ≤ p i
  equation : ∀ i, p i = f i + D.L u i
  complementary : ∀ i, u i * p i = 0

omit [IsStrictOrderedRing K] in
theorem pair_iff {u : ι → K} : D.Pair D.a u (D.p u) ↔ D.Solves u :=
  ⟨fun h => ⟨h.potential, h.residual, h.complementary⟩, fun h =>
    ⟨h.1, h.2.1, fun _ => rfl, h.2.2⟩⟩

variable {D} {f g u v p q : ι → K}

theorem Pair.sum (h : D.Pair f u p) : ∑ i, p i = ∑ i, f i := by
  have hz : ∑ i, D.L u i = 0 := by
    have he := D.sum_p u
    unfold Data.p at he
    rw [Finset.sum_add_distrib, D.mass] at he
    exact add_left_cancel (he.trans (add_zero _).symm)
  simp_rw [h.equation, Finset.sum_add_distrib, hz, add_zero]

/-- The potential is antitone in the load. Positivity of the larger
total alone suffices, since it leaves a nonempty boundary for comparison. -/
theorem Pair.potential_le (h : D.Pair f u p) (h' : D.Pair g v q)
    (hfg : ∀ i, f i ≤ g i) (hg : 0 < ∑ i, g i) : ∀ i, v i ≤ u i := by
  classical
  let s := Finset.univ.filter fun i => 0 < v i
  have hzero (i) (hi : i ∈ s) : q i = 0 :=
    (mul_eq_zero.mp (h'.complementary i)).resolve_left (Finset.mem_filter.mp hi).2.ne'
  have hs : s ≠ Finset.univ := by
    intro he
    have hz : ∑ i, q i = 0 := Finset.sum_eq_zero fun i hi => hzero i (he.symm ▸ hi)
    exact hg.ne ((h'.sum).symm.trans hz).symm
  apply D.dirichlet_compare hs
  · intro i hi
    have hv : v i ≤ 0 := le_of_not_gt fun hvi => hi
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩)
    exact hv.trans (h.potential i)
  · intro i hi
    linarith only [hzero i hi, h'.equation i, h.equation i, h.residual i, hfg i]

/-- At a positive residual the increment dominates the local load increment. -/
theorem Pair.increment (h : D.Pair f u p) (h' : D.Pair g v q)
    (hfg : ∀ i, f i ≤ g i) (hg : 0 < ∑ i, g i) (i : ι) (hi : 0 < p i) :
    g i - f i ≤ q i - p i := by
  have hle := h.potential_le h' hfg hg
  have hu := (mul_eq_zero.mp (h.complementary i)).resolve_right hi.ne'
  have hv : v i = 0 := le_antisymm ((hle i).trans_eq hu) (h'.potential i)
  have hl : D.L u i ≤ D.L v i := by
    apply Finset.sum_le_sum
    intro j _
    rw [hu, hv]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hle j) _) (D.nonneg i j)
  linarith only [hl, h.equation i, h'.equation i]

theorem Pair.compare (h : D.Pair f u p) (h' : D.Pair g v q)
    (hfg : ∀ i, f i ≤ g i) (hg : 0 < ∑ i, g i) :
    (∀ i, v i ≤ u i) ∧ (∀ i, p i ≤ q i) ∧ ∀ i, 0 < p i → g i - f i ≤ q i - p i := by
  refine ⟨h.potential_le h' hfg hg, ?_, h.increment h' hfg hg⟩
  intro i
  rcases (h.residual i).eq_or_lt with hz | hp
  · exact hz.ge.trans (h'.residual i)
  · exact sub_nonneg.mp ((sub_nonneg.mpr (hfg i)).trans (h.increment h' hfg hg i hp))

theorem Pair.unique (h : D.Pair f u p) (h' : D.Pair f v q) (hf : 0 < ∑ i, f i) :
    u = v ∧ p = q := by
  obtain ⟨hvu, hpq, _⟩ := h.compare h' (fun _ => le_rfl) hf
  obtain ⟨huv, hqp, _⟩ := h'.compare h (fun _ => le_rfl) hf
  exact ⟨funext fun i => le_antisymm (huv i) (hvu i),
    funext fun i => le_antisymm (hpq i) (hqp i)⟩

def load (ρ b : ι → K) (t : K) (i : ι) : K := ρ i - t * b i

/-- Increasing the parameter shrinks the positive residual support and
enlarges the positive potential support. At any surviving coordinate the
residual decreases by at least the change in the local load. -/
theorem Pair.nested {ρ b : ι → K} {s t : K}
    (hs : D.Pair (load ρ b s) u p) (ht : D.Pair (load ρ b t) v q)
    (hb : ∀ i, 0 < b i) (hst : s < t) (hm : 0 < ∑ i, load ρ b s i) :
    (∀ i, u i ≤ v i) ∧ (∀ i, q i ≤ p i) ∧
    (∀ i, 0 < q i → 0 < p i ∧ q i < p i ∧ (t - s) * b i ≤ p i - q i) ∧
    (∀ i, p i = 0 → q i = 0) ∧ ∀ i, 0 < u i → 0 < v i := by
  have hle (i) : load ρ b t i ≤ load ρ b s i :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hst.le (hb i).le) _
  obtain ⟨huv, hqp, hδ⟩ := ht.compare hs hle hm
  refine ⟨huv, hqp, ?_, ?_, fun i h => h.trans_le (huv i)⟩
  · intro i hi
    have hd := hδ i hi
    unfold load at hd
    have hgap : (t - s) * b i ≤ p i - q i := by linarith only [hd]
    exact ⟨hi.trans_le (hqp i), sub_pos.mp ((mul_pos (sub_pos.mpr hst) (hb i)).trans_le hgap), hgap⟩
  · intro i hi
    exact le_antisymm ((hqp i).trans_eq hi) (ht.residual i)

def blend (r : K) (x y : ι → K) (i : ι) : K := (1 - r) * x i + r * y i

omit [IsStrictOrderedRing K] in
theorem L_blend (D : Data ι K) (r : K) (x y : ι → K) (i : ι) :
    D.L (blend r x y) i = blend r (D.L x) (D.L y) i := by
  unfold blend L
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A common choice of which side vanishes at each coordinate suffices.
This includes degenerate endpoints where both sides vanish. -/
theorem Pair.interpolate (h : D.Pair f u p) (h' : D.Pair g v q)
    (hface : ∀ i, (u i = 0 ∧ v i = 0) ∨ (p i = 0 ∧ q i = 0))
    {r : K} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    D.Pair (blend r f g) (blend r u v) (blend r p q) := by
  constructor
  · intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr') (h.potential i))
      (mul_nonneg hr (h'.potential i))
  · intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr') (h.residual i))
      (mul_nonneg hr (h'.residual i))
  · intro i
    rw [L_blend]
    unfold blend
    rw [h.equation i, h'.equation i]
    ring
  · intro i
    rcases hface i with ⟨hi, hi'⟩ | ⟨hi, hi'⟩ <;> simp [blend, hi, hi']

/-- If the pinned sets agree then the entire interval is a single affine
solution segment. -/
theorem Pair.interpolate_load {ρ b : ι → K} {s t : K}
    (hs : D.Pair (load ρ b s) u p) (ht : D.Pair (load ρ b t) v q)
    (hpin : ∀ i, p i = 0 ↔ q i = 0) {r : K} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    D.Pair (load ρ b ((1 - r) * s + r * t)) (blend r u v) (blend r p q) := by
  have hload : load ρ b ((1 - r) * s + r * t) = blend r (load ρ b s) (load ρ b t) := by
    funext i
    unfold load blend
    ring
  rw [hload]
  refine hs.interpolate ht (fun i => ?_) hr hr'
  by_cases hi : p i = 0
  · exact Or.inr ⟨hi, (hpin i).mp hi⟩
  · exact Or.inl ⟨(mul_eq_zero.mp (hs.complementary i)).resolve_right hi,
      (mul_eq_zero.mp (ht.complementary i)).resolve_right (mt (hpin i).mpr hi)⟩

/-- Normalizing the input and rescaling the terminal solution gives a
solution for every positive total, with no sign condition on the entries. -/
theorem exists_pair (D : Data ι K) (f : ι → K) (hf : 0 < ∑ i, f i) :
    ∃ u p, D.Pair f u p := by
  let m := ∑ i, f i
  have hm : 0 < m := hf
  let B : Data ι K := {
    D with
    a := fun i => f i / m
    mass := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ hm.ne' }
  let u := (B.run (Fintype.card ι - 1)).u
  have hu : B.Solves u := B.terminal.1
  refine ⟨fun i => m * u i, fun i => m * B.p u i, ?_⟩
  constructor
  · exact fun i => mul_nonneg hm.le (hu.1 i)
  · exact fun i => mul_nonneg hm.le (hu.2.1 i)
  · intro i
    have hL : D.L (fun j => m * u j) i = m * B.L u i := by
      unfold L
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change D.w i j * (m * u i - m * u j) = m * (D.w i j * (u i - u j))
      ring
    change m * (f i / m + B.L u i) = _
    rw [mul_add, mul_div_cancel₀ _ hm.ne', hL]
  · intro i
    rw [mul_mul_mul_comm, hu.2.2 i, mul_zero]

/-- Any solution at an intermediate parameter coincides with the affine
interpolant if the endpoints have the same pinned set. -/
theorem Pair.affine_interval {ρ b : ι → K} {s t z : K} {w r : ι → K}
    (hs : D.Pair (load ρ b s) u p) (ht : D.Pair (load ρ b t) v q)
    (hz : D.Pair (load ρ b z) w r)
    (hpin : ∀ i, p i = 0 ↔ q i = 0)
    (hst : s < t) (hsz : s ≤ z) (hzt : z ≤ t) (hm : 0 < ∑ i, load ρ b z i) :
    w = blend ((z - s) / (t - s)) u v ∧ r = blend ((z - s) / (t - s)) p q := by
  have hd := sub_pos.mpr hst
  let ratio := (z - s) / (t - s)
  have h0 : 0 ≤ ratio := div_nonneg (sub_nonneg.mpr hsz) hd.le
  have h1 : ratio ≤ 1 := (div_le_one hd).mpr (by linarith only [hzt])
  have hmid := hs.interpolate_load ht hpin h0 h1
  have he : (1 - ratio) * s + ratio * t = z := by
    have hh : ratio * (t - s) = z - s := div_mul_cancel₀ _ hd.ne'
    linarith only [hh]
  rw [he] at hmid
  exact hz.unique hmid hm


end Data
end Kemeny.Obstacle
end ObstacleSource

noncomputable section LineNetworkSource
/-! The line network as a connected conductance system. -/

namespace Kemeny.LineNetwork

open Doubling Resistance Reduction Offsets Obstacle
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
variable (G : DartGraph (Dart ι) V) (hd : G.MinThree) (hc : G.Connected)
  (hr : ∀ i, (G.rev i).1 = i.1)

def basis (j i : ι) : ℝ := if i=j then 1 else 0
def conductance (i j : ι) : ℝ := if i=j then 0 else -laplacian G (basis i) j

theorem coefficient (u : ι → ℝ) (i : ι) :
    laplacian G u i = dot u (laplacian G (basis i)) := by
  rw [← laplacian_symmetric]
  simp [dot,basis,ite_mul]

theorem symm (i j : ι) : conductance G i j = conductance G j i := by
  have h := coefficient G (basis i) j
  simp [dot,basis,ite_mul] at h
  unfold conductance
  rw [h]
  split_ifs <;> first | rfl | simp_all

include hd in
theorem nonneg (i j : ι) : 0 ≤ conductance G i j := by
  unfold conductance
  split
  · exact le_rfl
  · rename_i h
    rw [neg_nonneg, local_formula G hd]
    apply Finset.sum_nonpos
    intro b _
    apply Finset.sum_nonpos
    intro d _
    have deg := G.degree_ge hd (j,b)
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by linarith)
    simp only [basis, ite_eq_right (Ne.symm h)]
    split <;> norm_num

theorem formula (u : ι → ℝ) (i : ι) :
    laplacian G u i = ∑ j, conductance G i j * (u i - u j) := by
  rw [coefficient]
  calc
    _ = ∑ j, (u j * laplacian G (basis i) j - u i * laplacian G (basis i) j) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_laplacian, mul_zero, sub_zero]
      rfl
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold conductance
      split
      · subst j; ring
      · ring

include hd hc hr in
theorem connected (s : Finset ι) (hs : s.Nonempty) (hp : s ≠ Finset.univ) :
    ∃ i ∈ s, ∃ j ∉ s, 0 < conductance G i j := by
  obtain ⟨e,he⟩ := hs
  obtain ⟨f,hf⟩ : ∃ f, f ∉ s := by
    by_contra! h
    exact hp (Finset.eq_univ_of_forall h)
  by_contra! h
  let u : ι → ℝ := fun j => if j ∈ s then 1 else 0
  have hu : laplacian G u = 0 := by
    funext i
    rw [formula]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · simp [u,hi,hj]
    · rw [le_antisymm (h i hi j hj) (nonneg G hd i j), zero_mul]
    · rw [symm G, le_antisymm (h j hj i hi) (nonneg G hd j i), zero_mul]
    · simp [u,hi,hj]
  have z := laplacian_symmetric G u (curvature G hd hc (inject e f))
  rw [laplacian_curvature G hd hc hr (balanced e f),hu] at z
  simp [dot,inject,mul_sub,Finset.sum_sub_distrib,mul_ite,u,he,hf] at z

/-- Choose the load by applying the column identity to one reference edge. -/
def loadAt (H : ι → ι → ℝ) (e i : ι) : ℝ :=
  basis e i + laplacian G (action H (basis e)) i

def data (hd : G.MinThree) (hc : G.Connected) (hr : ∀ i, (G.rev i).1 = i.1)
    (e : ι) : Data ι ℝ where
  w := conductance G
  nonneg := nonneg G hd
  symm := symm G
  connected := connected G hd hc hr
  a := loadAt G (H (G.fundamental hd hc)) e
  mass := by simp [loadAt,Finset.sum_add_distrib,sum_laplacian,basis]

theorem constant_sub (c : ℝ) (u : ι → ℝ) :
    laplacian G (fun j => c - u j) = fun i => -laplacian G u i := by
  funext i
  rw [formula,formula, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

include hd hc hr in
theorem column (e : ι) (x : ι → ℝ) (hx : ∑ i, x i = 1) (i : ι) :
    let M := H (G.fundamental hd hc)
    laplacian G (action M x) i = loadAt G M e i - x i := by
  let M := H (G.fundamental hd hc)
  let y := fun j => x j - basis e j
  have hy : ∑ j, y j = 0 := by simp [y,Finset.sum_sub_distrib,basis,hx]
  have h := laplacian_curvature G hd hc hr hy
  unfold curvature at h
  rw [constant_sub] at h
  have he : action M y = fun j => action M x j - action M (basis e) j := by
    funext j
    simp [action,y,mul_sub,Finset.sum_sub_distrib]
  have h' : -laplacian G (action M y) i = y i := congrFun h i
  rw [he,coefficient] at h'
  simp only [dot,sub_mul,Finset.sum_sub_distrib] at h'
  change laplacian G (action M x) i = basis e i + laplacian G (action M (basis e)) i - x i
  rw [coefficient, coefficient G (action M (basis e))]
  unfold dot
  unfold y at h'
  linarith only [h']

end Kemeny.LineNetwork
end LineNetworkSource

noncomputable section BridgeRuleSource
/-! Unit transfers from bridges. The receiving edge need not be a nonbridge. -/

namespace Kemeny.BridgeRule

open Doubling Resistance Reduction Offsets Obstacle LineNetwork
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]

/-- A side of a separating node e in a conductance network. -/
def Side (D : Data ι ℝ) (e : ι) (S : Finset ι) : Prop :=
  e ∉ S ∧ S.Nonempty ∧ ∀ i, i ≠ e → i ∉ S → ∀ j ∈ S, D.w i j = 0

theorem voltages {D : Data ι ℝ} {e f : ι} {S : Finset ι} (sep : Side D e S)
    (hf : f ∈ S) {u : ι → ℝ} (he : u e = 0) (hu : D.L u = inject f e) :
    0 < u f ∧ (∀ i, u i ≤ u f) ∧ (∀ i, i ∉ S → u i = 0) := by
  have hfe : f ≠ e := fun eq => sep.1 (eq ▸ hf)
  have lo (i) : 0 ≤ u i := by
    apply D.maximum_principle (s := Finset.univ.erase e) (by simp) _ _ i
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hj
      exact (hj ▸ he.ge : 0 ≤ u j)
    · intro j hj
      rw [hu]
      simp only [inject,ite_eq_right (Finset.mem_erase.mp hj).1]
      split <;> norm_num
  have hi (i) : u i ≤ u f := by
    apply sub_nonneg.mp
    apply D.maximum_principle (s := Finset.univ.erase f) (u := fun j => u f - u j) (by simp) _ _ i
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hj
      rw [hj,sub_self]
    · intro j hj
      have hn : D.L (fun j => u f - u j) j = - D.L u j := by
        unfold Data.L
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun _ _ => ?_
        ring
      rw [hn, hu]
      simp only [inject,ite_eq_right (Finset.mem_erase.mp hj).1]
      split <;> norm_num
  have hp : 0 < u f := by
    by_contra! h
    have h0 : D.L u f = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [show u f = u j by linarith [lo j, hi j], sub_self, mul_zero]
    rw [hu] at h0
    simp [inject,hfe] at h0
  refine ⟨hp,hi,?_⟩
  let v := fun j => if j ∈ S then (0:ℝ) else -u j
  let T := (Finset.univ.erase e).filter (fun j => j ∉ S)
  have ht : T ≠ Finset.univ := by
    intro eq
    have : e ∈ T := eq.symm ▸ Finset.mem_univ e
    simp [T] at this
  have hv : ∀ i, 0 ≤ v i := by
    apply D.maximum_principle ht
    · intro i h
      by_cases hs : i ∈ S
      · simp [v,hs]
      · have : i = e := by
          by_contra hn
          exact h (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hn,Finset.mem_univ _⟩,hs⟩)
        simp [v,this,he]
    · intro i h
      obtain ⟨hie,hs⟩ := Finset.mem_filter.mp h
      have ne := (Finset.mem_erase.mp hie).1
      have nf : i ≠ f := fun eq => hs (eq.symm ▸ hf)
      have eq : D.L v i = - D.L u i := by
        unfold Data.L
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ S
        · rw [sep.2.2 i ne hs j hj, zero_mul, zero_mul, neg_zero]
        · simp only [v,ite_eq_right hj,ite_eq_right hs]
          ring
      simp [eq,hu,inject,ne,nf]
  intro i h
  have h' := hv i
  simp only [v,ite_eq_right h] at h'
  linarith [lo i]

variable (G : DartGraph (Dart ι) V) (hd : G.MinThree) (hc : G.Connected)
  (hr : ∀ i, (G.rev i).1 = i.1)

include hd in
theorem another (e : ι) (b : Bool) :
    ∃ d, d ∈ G.outgoing (G.tail (e,b)) ∧ d.1 ≠ e := by
  by_contra! h
  have sub : G.outgoing (G.tail (e,b)) ⊆ {(e,false),(e,true)} := by
    rintro ⟨i,c⟩ hi
    have he : i = e := h (i,c) hi
    cases c <;> simp [he]
  have hle := (Finset.card_le_card sub).trans Finset.card_le_two
  have hge := hd (e,b)
  unfold DartGraph.degree at hge
  omega

include hd in
theorem separate (i j : ι) (hne : i ≠ j)
    (h : ∀ a b, G.tail (i,a) ≠ G.tail (j,b)) : conductance G i j = 0 := by
  rw [conductance,ite_eq_right hne,local_formula G hd]
  rw [neg_eq_zero]
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  rintro ⟨k,a⟩ hk
  have ht := (Finset.mem_filter.mp hk).2
  have hn : k ≠ i := fun he => h a b (he ▸ ht)
  simp [basis,hn,hne.symm]

include hd hc hr in
theorem light (e : ι) (he : Bridge G e) (l : ι → ℤ) :
    ∃ S, Side (data G hd hc hr e) e S ∧
      2 * (∑ i ∈ S, l i) + l e ≤ ∑ i, l i := by
  classical
  obtain ⟨A,ha,hb,ha'⟩ := he
  let p := fun i => G.tail (i,false) ∈ A
  let T := Finset.univ.erase e
  let S := T.filter p
  let U := T.filter (fun i => ¬ p i)
  have hf (i : ι) (hi : i ≠ e) (c : Bool) : G.tail (i,c) ∈ A ↔ p i := by
    cases c
    · rfl
    · have h := ha' (i,false) hi
      rw [rev_endpoint G hr] at h
      exact h.symm
  have neS : S.Nonempty := by
    obtain ⟨⟨i,c⟩,hi,hn⟩ := another G hd e false
    have h : G.tail (i,c) = G.tail (e,false) := (Finset.mem_filter.mp hi).2
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hn,Finset.mem_univ _⟩,?_⟩⟩
    exact (hf i hn c).mp (h.symm ▸ ha)
  have neU : U.Nonempty := by
    obtain ⟨⟨i,c⟩,hi,hn⟩ := another G hd e true
    have h : G.tail (i,c) = G.tail (e,true) := (Finset.mem_filter.mp hi).2
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hn,Finset.mem_univ _⟩,?_⟩⟩
    intro hp
    exact hb (h ▸ (hf i hn c).mpr hp)
  have sep (i j : ι) (hi : i ∈ U) (hj : j ∈ S) : conductance G i j = 0 := by
    obtain ⟨hi,hin⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hjn⟩ := Finset.mem_filter.mp hj
    refine separate G hd i j (fun h => hin (h.symm ▸ hjn)) ?_
    intro a b eq
    apply hin
    rw [← hf i (Finset.mem_erase.mp hi).1 a, eq]
    exact (hf j (Finset.mem_erase.mp hj).1 b).mpr hjn
  have sum : (∑ i ∈ S, l i) + (∑ i ∈ U, l i) + l e = ∑ i, l i := by
    unfold S U
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  rcases le_total (∑ i ∈ S, l i) (∑ i ∈ U, l i) with h|h
  · refine ⟨S,⟨by simp [S,T],neS,?_⟩,by omega⟩
    intro i hi hn j hj
    exact sep i j (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,
      fun hp => hn (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,hp⟩)⟩) hj
  · refine ⟨U,⟨by simp [U,T],neU,?_⟩,by omega⟩
    intro i hi hn j hj
    change conductance G i j = 0
    rw [LineNetwork.symm]
    refine sep j i hj (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,?_⟩)
    by_contra hp
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,hp⟩)

include hd hc hr in
theorem optimal {b l : ι → ℤ} {m : ℕ} (e : ι) (he : Bridge G e)
    (hb : ∀ i, 0 ≤ b i) (hbe : b e = 1)
    (opt : maximizes (H (G.fundamental hd hc)) b m l) : l e = 1 := by
  let M := H (G.fundamental hd hc)
  let R := fun i j => 2*M i j - M i i - M j j
  let D := data G hd hc hr e
  have ms : ∀ i j, M i j = M j i := symmetric _
  have rs (i j) : R i j = R j i := by unfold R; rw [ms i j]; ring
  have rd (i) : R i i = 0 := by unfold R; ring
  obtain ⟨S,hsep,hm⟩ := light G hd hc hr e he l
  rw [opt.1.1] at hm
  obtain ⟨f,hf⟩ := hsep.2.1
  let w := curvature G hd hc (inject f e)
  let u := fun i => w i - w e
  have hu : D.L u = inject f e := by
    have hw := laplacian_curvature G hd hc hr (balanced f e)
    funext i
    refine Eq.trans ?_ (congrFun hw i)
    rw [formula]
    change (∑ j, conductance G i j * (u i - u j)) =
      ∑ j, conductance G i j * (w i - w j)
    simp [u]
  obtain ⟨hp,hi,ho⟩ := voltages hsep hf (show u e = 0 from sub_self _) hu
  have eq (j) : 2 * u j = R f e + R e j - R f j := by
    have a (i) : action M (inject f e) i = M i f - M i e := by
      simp [action,inject,mul_sub,Finset.sum_sub_distrib,mul_ite]
    have t : u j = action M (inject f e) e - action M (inject f e) j := by
      unfold u w curvature M
      ring
    rw [t,a,a]
    unfold R
    linarith only [ms e f,ms j f,ms j e]
  have pos : R f e = u f := by linarith only [eq f,rd f,rs f e]
  have rep (i j) : 2*M i j = M i i + M j j + R i j := by unfold R;ring
  have hh : M e e ≤ M f f := (diag_eq_two_iff G hd hc hr e).mpr he |>.trans_le
    (diag_ge_two G hd hc f)
  exact Transfer.maximizing_donor (h := fun i => M i i) rs rd
    (fun j hj => by linarith only [eq j,ho j hj])
    (fun j _ => by linarith only [eq j,hi j,pos])
    rep opt hb hbe hsep.1 hf hm hh (pos.symm ▸ hp)


end Kemeny.BridgeRule
end BridgeRuleSource

noncomputable section RadiusSource
/-! Optimality over a translated simplex and a certified search ball. -/

namespace Kemeny.Radius
open Offsets

variable {ι : Type*} [Fintype ι] {H : ι → ι → ℝ} {x b : ι → ℝ} {m : ℝ}

def Best (H : ι → ι → ℝ) (b : ι → ℝ) (m : ℝ) (x : ι → ℝ) : Prop :=
  (∑ i, x i) = m ∧ (∀ i, b i ≤ x i) ∧
  ∀ y, (∑ i, y i) = m → (∀ i, b i ≤ y i) → form H y ≤ form H x

def Stationary (H : ι → ι → ℝ) (b x : ι → ℝ) (c : ℝ) : Prop :=
  ∀ i, action H x i ≤ c ∧ (b i < x i → action H x i = c)

theorem exchange (hs : ∀ i j, H i j = H j i) (opt : Best H b m x)
    (i j : ι) (hi : b i < x i) : action H x j ≤ action H x i := by
  classical
  by_contra! hab
  let y := fun l => (if l = j then (1:ℝ) else 0) - (if l = i then 1 else 0)
  have hy : ∑ l, y l = 0 := by simp [y, Finset.sum_sub_distrib]
  have hdot : dot y (action H x) = action H x j - action H x i := by
    simp [y, dot, sub_mul, Finset.sum_sub_distrib, ite_mul]
  let a := action H x j - action H x i
  let d := form H y
  have ha : 0 < a := sub_pos.mpr hab
  have hd : 0 < a + |d| := add_pos_of_pos_of_nonneg ha (abs_nonneg _)
  let t := min (x i - b i) (a / (a + |d|))
  have ht : 0 < t := lt_min (sub_pos.mpr hi) (div_pos ha hd)
  have hti : t ≤ x i - b i := min_le_left _ _
  have hta : t * (a + |d|) ≤ a := (le_div_iff₀ hd).mp (min_le_right _ _)
  have htd : 0 < 2 * a + t*d := by
    nlinarith only [hta, ha, mul_pos ht ha, mul_le_mul_of_nonneg_left (neg_le_abs d) ht.le]
  have bound := opt.2.2 (fun l => x l + t*y l)
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hy, opt.1, mul_zero, add_zero])
    (by
      intro l
      have hl := opt.2.1 l
      unfold y
      by_cases h : l = i
      · subst l
        split_ifs <;> linarith
      · split_ifs <;> linarith)
  rw [form_expand hs, hdot] at bound
  change form H x + 2*t*a + t^2*d ≤ form H x at bound
  nlinarith only [bound, mul_pos ht htd]

theorem stationary [Nonempty ι] (hs : ∀ i j, H i j = H j i) (opt : Best H b m x) :
    ∃ c, Stationary H b x c := by
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (action H x) Finset.univ_nonempty
  exact ⟨_, fun i => ⟨hj i (Finset.mem_univ _), fun hi =>
    le_antisymm (hj i (Finset.mem_univ _)) (exchange hs opt i j hi)⟩⟩

theorem expansion (hs : ∀ i j, H i j = H j i) (x y : ι → ℝ) :
    form H y = form H x + 2 * dot (fun i => y i - x i) (action H x) +
      form H (fun i => y i - x i) := by
  have h := form_expand hs x (fun i => y i - x i) 1
  simpa [show (fun i => x i + (y i - x i)) = y by funext i; ring] using h

theorem tangent {c : ℝ} (st : Stationary H b x c)
    {y : ι → ℝ} (hy : ∑ i, y i = ∑ i, x i) (hb : ∀ i, b i ≤ y i) :
    dot (fun i => y i - x i) (action H x) ≤ 0 ∧
    ((∀ i, x i ≤ b i → y i = x i) → dot (fun i => y i - x i) (action H x) = 0) := by
  have z : ∑ i, (y i - x i)*c = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hy, sub_self, zero_mul]
  constructor
  · refine le_trans (Finset.sum_le_sum ?_) z.le
    intro i _
    rcases lt_or_ge (b i) (x i) with h|h
    · rw [(st i).2 h]
    · exact mul_le_mul_of_nonneg_left (st i).1 (sub_nonneg.mpr (h.trans (hb i)))
  · intro hfix
    refine Eq.trans (Finset.sum_congr rfl ?_) z
    intro i _
    rcases lt_or_ge (b i) (x i) with h|h
    · rw [(st i).2 h]
    · simp [hfix i h]

theorem sufficient (hs : ∀ i j, H i j = H j i) (hc : Support.Curved H)
    {c : ℝ} (st : Stationary H b x c) (hx : ∑ i, x i = m) (hb : ∀ i, b i ≤ x i) :
    Best H b m x := by
  refine ⟨hx,hb,?_⟩
  intro y hy hby
  have ht := (tangent st (hy.trans hx.symm) hby).1
  have hu := hc (fun i => y i - x i) (by rw [Finset.sum_sub_distrib, hy, hx, sub_self])
  have hn : 0 ≤ ∑ i, (y i - x i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [ht, hu, hn, expansion hs x y]

variable {B : ι → ℤ} {M : ℕ}

def Rounded (x : ι → ℝ) (z : ι → ℤ) : Prop :=
  ∀ i, z i = ⌊x i⌋ ∨ (z i = ⌊x i⌋ + 1 ∧ (⌊x i⌋ : ℝ) < x i)

theorem round_exists (hx : ∑ i, x i = (M : ℝ)) (hb : ∀ i, (B i : ℝ) ≤ x i) :
    ∃ z, admissible B M z ∧ Rounded x z := by
  classical
  let f := fun i => ⌊x i⌋
  let s := Finset.univ.filter fun i => (f i : ℝ) < x i
  have hl : (∑ i, f i) ≤ (M : ℤ) := by
    have ht := (Finset.sum_le_sum (s := Finset.univ) fun i _ => Int.floor_le (x i)).trans_eq hx
    exact_mod_cast ht
  have hu : (M : ℤ) ≤ ∑ i, (f i + if i ∈ s then (1:ℤ) else 0) := by
    have ht : (M : ℝ) ≤ ∑ i, ((f i : ℝ) + if i ∈ s then (1:ℝ) else 0) := by
      rw [← hx]
      refine Finset.sum_le_sum fun i _ => ?_
      split
      · exact (Int.lt_floor_add_one _).le
      · rename_i hn
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hn
        simpa using hn
    exact_mod_cast ht
  rw [Finset.sum_add_distrib, Finset.sum_boole] at hu
  have hf : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
  rw [hf] at hu
  obtain ⟨t,ts,tc⟩ := Finset.exists_subset_card_eq
    (show ((M:ℤ) - ∑ i, f i).toNat ≤ s.card by omega)
  refine ⟨fun i => f i + if i ∈ t then 1 else 0, ⟨?_,?_⟩, ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_boole,
      show Finset.univ.filter (fun i => i ∈ t) = t by ext; simp]
    omega
  · intro i
    have h : B i ≤ f i := Int.le_floor.mpr (hb i)
    dsimp only
    split <;> omega
  · intro i
    dsimp only
    split
    · rename_i hi
      exact Or.inr ⟨rfl,(Finset.mem_filter.mp (ts hi)).2⟩
    · exact Or.inl (add_zero _)

theorem bound [Nonempty ι] (hs : ∀ i j, H i j = H j i) (hc : Support.Curved H)
    (opt : Best H (liftInt B) M x) {z l : ι → ℤ} (hz : admissible B M z)
    (hr : Rounded x z) (hl : maximizes H B M l) :
    (∑ i, ((l i : ℝ) - x i)^2) ≤ 3 * (-form H (fun i => (z i : ℝ) - x i)) := by
  obtain ⟨c,st⟩ := stationary hs opt
  have sum {v} (h : admissible B M v) : ∑ i, liftInt (K := ℝ) v i = ∑ i, x i := by
    simp only [liftInt, ← Int.cast_sum, h.1, Int.cast_natCast, opt.1]
  have lo {v} (h : admissible B M v) (i : ι) :
      liftInt (K := ℝ) B i ≤ liftInt v i := Int.cast_le.mpr (h.2 i)
  have tz := (tangent st (sum hz) (lo hz)).2 (by
    intro i h
    have a : x i = (B i : ℝ) := le_antisymm h (opt.2.1 i)
    rcases hr i with e|⟨_,e⟩
    · simp [liftInt, e, a]
    · simp [a] at e)
  have tl := (tangent st (sum hl.1) (lo hl.1)).1
  have cu := hc (fun i => liftInt l i - x i)
    (by rw [Finset.sum_sub_distrib, sum hl.1, sub_self])
  have maxl := hl.2 _ hz
  rw [expansion hs x (liftInt z), expansion hs x (liftInt l), tz] at maxl
  unfold liftInt at *
  linarith only [cu,tl,maxl]


end Kemeny.Radius
end RadiusSource

noncomputable section PathLinkSource
/-! Equivalent complementarity and real length problems on every paired core. -/

namespace Kemeny.PathLink

open Doubling Resistance Reduction Offsets Obstacle Obstacle.Data LineNetwork Radius
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
variable (G : DartGraph (Dart ι) V) (hd : G.MinThree) (hc : G.Connected)
  (hr : ∀ i, (G.rev i).1 = i.1)

include hd hc hr in
theorem bridge {B l : ι → ℤ} {m : ℕ} (e : ι) (he : Bridge G e)
    (hb : ∀ i, 0 < B i) (hbe : B e = 1)
    (opt : maximizesKemeny (unitExpansion G hd) hb m l) : l e = 1 := by
  let _ : Nonempty ι := ⟨e⟩
  have hP := (G.isFundamental hd hc (fun _ => 1) (fun _ => Nat.one_pos)).poisson
  exact BridgeRule.optimal G hd hc hr e he (fun i => (hb i).le) hbe
    ((maximizesKemeny_iff hb hP).mp opt)

include hd hc hr in
theorem pair_iff_best (e : ι) (x b : ι → ℝ) (t : ℝ) :
    let D := data G hd hc hr e
    let M := H (G.fundamental hd hc)
    Best M (fun i => t*b i) 1 x ↔
      ∃ u, D.Pair (load D.a b t) u (fun i => x i - t*b i) := by
  let _ : Nonempty ι := ⟨e⟩
  intro D M
  have ms : ∀ i j, M i j = M j i := symmetric _
  have coeff (u : ι → ℝ) : D.L u = laplacian G u :=
    funext fun i => (formula G u i).symm
  constructor
  · intro opt
    obtain ⟨c, h⟩ := Radius.stationary ms opt
    refine ⟨fun i => c - action M x i, fun i => sub_nonneg.mpr (h i).1,
      fun i => sub_nonneg.mpr (opt.2.1 i),?_,?_⟩
    · intro i
      rw [coeff, constant_sub]
      dsimp only
      rw [column G hd hc hr e x opt.1 i]
      unfold load
      change x i - t*b i = loadAt G M e i - t*b i + -(loadAt G M e i - x i)
      ring
    · intro i
      rcases (opt.2.1 i).eq_or_lt with hi|hi
      · dsimp only at hi
        rw [hi,sub_self,mul_zero]
      · rw [(h i).2 hi,sub_self,zero_mul]
  · rintro ⟨u,h⟩
    have hx : ∑ i, x i = 1 := by
      have hh := h.sum
      simp only [load,Finset.sum_sub_distrib,D.mass] at hh
      linarith only [hh]
    have hu : ∀ i, D.L u i = x i - D.a i := by
      intro i
      have hi := h.equation i
      unfold load at hi
      linarith only [hi]
    have hl : ∀ i, D.L (fun j => action M x j + u j) i = 0 := by
      intro i
      have hh := D.L_add (action M x) u 1 i
      simp only [one_mul,hu] at hh
      rw [hh, coeff, column G hd hc hr e x hx i]
      change loadAt G M e i - x i + (x i - loadAt G M e i) = 0
      ring
    let w := fun i => action M x i + u i
    have eq (i) : w i = w e := by
      have hh := laplacian_symmetric G w (curvature G hd hc (inject i e))
      have hz : laplacian G w = 0 := (coeff w).symm.trans (funext hl)
      rw [hz,laplacian_curvature G hd hc hr (balanced i e)] at hh
      simpa [inject,dot,mul_sub,mul_ite,Finset.sum_sub_distrib,sub_eq_zero] using hh
    have st : Stationary M (fun i => t*b i) x (w e) := by
      intro i
      rw [← eq i]
      refine ⟨le_add_of_nonneg_right (h.potential i), fun hi => ?_⟩
      have hz := (mul_eq_zero.mp (h.complementary i)).resolve_right (sub_ne_zero.mpr hi.ne')
      simp [w,hz]
    have hP := (G.isFundamental hd hc (fun _ => 1) (fun _ => Nat.one_pos)).poisson
    exact sufficient ms ((compatible G hd hr).curvature hP) st hx
      (fun i => sub_nonneg.mp (h.residual i))

include hd hc hr in
theorem nested (e : ι) (x y b : ι → ℝ) (s t : ℝ) (hst : s < t)
    (hb : ∀ i, 0 < b i) (ht : t * ∑ i, b i ≤ 1)
    (hx : Best (H (G.fundamental hd hc)) (fun i => s*b i) 1 x)
    (hy : Best (H (G.fundamental hd hc)) (fun i => t*b i) 1 y) :
    ∀ i, y i - t*b i ≤ x i - s*b i := by
  obtain ⟨u,hu⟩ := (pair_iff_best G hd hc hr e x b s).mp hx
  obtain ⟨v,hv⟩ := (pair_iff_best G hd hc hr e y b t).mp hy
  have hm : 0 < ∑ i, load (data G hd hc hr e).a b s i := by
    simp only [load, Finset.sum_sub_distrib, ← Finset.mul_sum, Data.mass]
    have hp := Finset.sum_pos (s := Finset.univ) (fun i _ => hb i) ⟨e,Finset.mem_univ _⟩
    exact sub_pos.mpr ((mul_lt_mul_of_pos_right hst hp).trans_le ht)
  exact (hu.nested hv hb hst hm).2.1


omit [DecidableEq ι] in
theorem scale {x b : ι → ℝ} {m : ℝ} (hm : 0 < m) {M : ι → ι → ℝ}
    (opt : Best M (fun i => 1 / m * b i) 1 x) :
    Best M b m (fun i => m * x i) := by
  have homogeneous (z : ι → ℝ) :
      form M (fun i => m * z i) = m * m * form M z := by
    have act (i) : action M (fun i => m * z i) i = m * action M z i := by
      unfold action
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    unfold form dot
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [act]
    ring
  refine ⟨by rw [← Finset.mul_sum,opt.1,mul_one],?_,?_⟩
  · intro i
    have h := mul_le_mul_of_nonneg_left (opt.2.1 i) hm.le
    simpa [← mul_assoc, hm.ne'] using h
  · intro y hy hb
    have h := opt.2.2 (fun i => 1 / m * y i)
      (by rw [← Finset.mul_sum, hy,div_mul_cancel₀ _ hm.ne'])
      (fun i => mul_le_mul_of_nonneg_left (hb i) (one_div_pos.mpr hm).le)
    have he := mul_le_mul_of_nonneg_left h (mul_self_nonneg m)
    rw [← homogeneous, ← homogeneous] at he
    simpa [← mul_assoc,hm.ne'] using he


end Kemeny.PathLink
end PathLinkSource

noncomputable section GraphBridgeSource
namespace Kemeny.GraphK
open Strand Doubling Offsets PairEdges

variable {ι V : Type} {C : DartGraph (Dart ι) V}
  (hr : ∀ d, (C.rev d).1 = d.1) {e : ι} (he : Bridge C e)

include hr he in
theorem alone {i : Dart ι} (hi : i.1 = e) :
    C.tail i ≠ C.tail (C.rev i) ∧
    ∀ j, C.tail i = C.tail j → C.tail (C.rev i) = C.tail (C.rev j) → i = j := by
  obtain ⟨S,x,y,z⟩ := he
  have cross (k : Dart ι) (hk : k.1 = e) : ¬ (C.tail k ∈ S ↔ C.tail (C.rev k) ∈ S) := by
    rcases k with ⟨u,b⟩
    change u = e at hk
    subst u
    have t : C.rev (e,b) = (e,!b) := by
      refine Prod.ext (hr _) ?_
      have ne : (C.rev (e,b)).2 ≠ b := fun a => C.fixedFree (e,b) (Prod.ext (hr _) a)
      cases b <;> cases h : (C.rev (e,_)).2 <;> simp_all
    rw [t]
    cases b <;> simp [x,y]
  constructor
  · intro t
    exact cross i hi (by rw [t])
  intro j ha hb
  have hj : j.1 = e := by
    by_contra h
    exact cross i hi (by rw [ha,hb]; exact z j h)
  by_contra h
  have t : C.rev i = j := by
    apply Prod.ext
    · rw [hr,hi,hj]
    have h₁ : (C.rev i).2 ≠ i.2 := fun k => C.fixedFree i (Prod.ext (hr i) k)
    have h₂ : i.2 ≠ j.2 := fun k => h (Prod.ext (hi.trans hj.symm) k)
    revert h₁ h₂
    cases (C.rev i).2 <;> cases i.2 <;> cases j.2 <;> decide
  exact cross i hi (by rw [t,ha])

include hr he in
theorem bridge_legal {l t : ι → ℤ} (leg : Legal C (dep l))
    (ht : ∀ i, i ≠ e → l i ≤ t i) : Legal C (dep t) := by
  have mono (d : Dart ι) (hd : d.1 ≠ e) : dep l d ≤ dep t d := by
    have := ht d.1 hd
    unfold dep
    omega
  constructor
  · intro i eq
    by_cases h : i.1 = e
    · exact ((alone hr he h).1 eq).elim
    exact (leg.1 i eq).trans (mono i h)
  intro i j a b x y
  by_cases h : i.1 = e
  · exact (alone hr he h).2 j a b
  by_cases k : j.1 = e
  · exact ((alone hr he k).2 i a.symm b.symm).symm
  exact leg.2 i j a b (by have := mono i h; omega) (by have := mono j k; omega)

variable {D : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  {G : DartGraph D V} (hd : MinTwo G)

theorem graph_bridge (hc : G.Connected) (hs : Simple G) (opt : Best G)
    {m : ℕ} (hm : Fintype.card D = 2*m) (u : Edge (core hd))
    (hu : Bridge (pairGraph (core hd)) u) : depth hd u.val = 0 := by
  let H := pairGraph (core hd)
  let ψ := pairIso (core hd)
  have h3 : H.MinThree := paired_min _ (core_min hd)
  have cc : H.Connected := paired_conn _ (core_conn hd hc)
  have r : ∀ d, (H.rev d).1 = d.1 := fun _ => rfl
  let b := fun i => if i = u then (1 : ℤ) else lengths ψ i
  have hb : ∀ i, 0 < b i := by
    intro i
    unfold b
    split
    · exact Int.zero_lt_one
    exact length_pos ψ i
  have had : admissible b m (lengths ψ) := by
    refine ⟨length_sum ψ r hc u hm,fun i => ?_⟩
    unfold b
    split
    · have := length_pos ψ i; omega
    exact le_rfl
  have maxK : maximizesKemeny (unitExpansion H h3) hb m (lengths ψ) := by
    refine ⟨had,fun s t ht z => ?_⟩
    have legal := bridge_legal r hu (original_legal ψ r hs) (t:=t)
      (fun i hi => by simpa [b,hi] using ht.2 i)
    exact compare ψ r h3 cc hb hc hm opt u had ht legal z s
  have h := PathLink.bridge H h3 cc r u hu hb (by simp [b]) maxK
  change (depth hd u.val : ℤ) + 1 = 1 at h
  omega

end Kemeny.GraphK
end GraphBridgeSource
