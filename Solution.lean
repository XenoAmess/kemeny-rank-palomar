module
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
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
noncomputable section SwitchSource
/-!
# Comparison of the four rank-four candidate values
The inputs here are the four rational functions with their integer rounding
losses. The comparison does not assert that the four candidates exhaust all
graphs or that a graph realizes any particular value.
-/
namespace Kemeny.Switch
def lossS (m : ℕ) : ℚ :=
  let k : ℚ := (m % 4 : ℕ)
  k * (4 - k) / 2
def lossP (m : ℕ) : ℚ := 3 / 2 * ((m - 9) % 2 : ℕ)
/-- The lower integer and its successor give the two losses.
The numerator of the fractional part is j and the lower integer is f. -/
def localF (j f : ℕ) : ℚ :=
  min (9 / 2 * ((j : ℚ) / 27) ^ 2 + 5 / 6 * (f % 2 : ℕ))
      (9 / 2 * (1 - (j : ℚ) / 27) ^ 2 + 5 / 6 * ((f + 1) % 2 : ℕ))
def lossF (m : ℕ) : ℚ := localF (16 * m % 27) (16 * m / 27 - 4)
def localT (k : ℕ) : ℚ := if k = 1 then 0 else if k = 3 then 5 / 3 else 19 / 12
def lossT (m : ℕ) : ℚ := localT (m % 4)
def S (m : ℕ) : ℚ := 13 * (m : ℚ) ^ 2 / 2 - 14 * m - 4 - lossS m
def P (m : ℕ) : ℚ := 13 * (m : ℚ) ^ 2 / 2 - 12 * m - 149 / 2 - lossP m
def F (m : ℕ) : ℚ := 533 * (m : ℚ) ^ 2 / 81 - 97 * m / 6 - 61 / 2 - lossF m
def T (m : ℕ) : ℚ := 79 * (m : ℚ) ^ 2 / 12 - 107 * m / 6 - 27 / 4 - lossT m
def best (m : ℕ) : ℚ := max (max (S m) (P m)) (max (F m) (T m))
theorem lossS_bounds (m : ℕ) : 0 ≤ lossS m ∧ lossS m ≤ 2 := by
  have h : ∀ k : Fin 4, 0 ≤ (k.val : ℚ) * (4 - k.val) / 2 ∧
      (k.val : ℚ) * (4 - k.val) / 2 ≤ 2 := by decide +kernel
  exact h ⟨m % 4, Nat.mod_lt _ (by decide)⟩
theorem lossP_bounds (m : ℕ) : 0 ≤ lossP m ∧ lossP m ≤ 3 / 2 := by
  have h : ∀ k : Fin 2, 0 ≤ 3 / 2 * (k.val : ℚ) ∧ 3 / 2 * (k.val : ℚ) ≤ 3 / 2 := by
    decide +kernel
  exact h ⟨(m - 9) % 2, Nat.mod_lt _ (by decide)⟩
/-- All 27 residues and both parities are checked by the Lean kernel. -/
theorem localF_bounds (j f : ℕ) (hj : j < 27) :
    0 ≤ localF j f ∧ localF j f ≤ 128 / 81 := by
  have h : ∀ r : Fin 27, ∀ b : Fin 2,
      0 ≤ localF r b ∧ localF r b ≤ 128 / 81 := by decide +kernel
  have hr : 0 ≤ localF j (f % 2) ∧ localF j (f % 2) ≤ 128 / 81 :=
    h ⟨j, hj⟩ ⟨f % 2, Nat.mod_lt _ (by decide)⟩
  simpa only [localF, Nat.mod_mod, Nat.mod_add_mod] using hr
theorem lossF_bounds (m : ℕ) : 0 ≤ lossF m ∧ lossF m ≤ 128 / 81 :=
  localF_bounds _ _ (Nat.mod_lt _ (by decide))
theorem lossF_sharp : lossF 28 = 128 / 81 := by decide +kernel
theorem lossT_bounds (m : ℕ) : 0 ≤ lossT m ∧ lossT m ≤ 5 / 3 := by
  have h : ∀ k : Fin 4, 0 ≤ localT k ∧ localT k ≤ 5 / 3 := by decide +kernel
  exact h ⟨m % 4, Nat.mod_lt _ (by decide)⟩
/-- Exact differences where the residue affects a change of maximizer. -/
theorem boundary_gaps :
    P 35 - S 35 = 1 ∧ P 36 = S 36 ∧ P 37 - S 37 = 5 ∧
    P 37 - F 37 = 1 / 3 ∧ F 38 - P 38 = 11 / 6 ∧
    T 525 - F 525 = 1 / 3 ∧ F 526 - T 526 = 1 / 6 := by
  decide +kernel
variable {m : ℕ}
theorem P_lt_S (hm : m ≤ 34) : P m < S m := by
  have h : (m : ℚ) ≤ 34 := by exact_mod_cast hm
  unfold P S
  linarith only [h, (lossS_bounds m).2, (lossP_bounds m).1]
theorem S_lt_P (hm : m = 35 ∨ 37 ≤ m) : S m < P m := by
  rcases hm with rfl | hm
  · linarith only [boundary_gaps.1]
  have h : 37 ≤ (m : ℚ) := by exact_mod_cast hm
  unfold S P
  linarith only [h, (lossP_bounds m).2, (lossS_bounds m).1]
theorem F_lt_P (hl : 16 ≤ m) (hu : m ≤ 37) : F m < P m := by
  by_cases he : m = 37
  · subst m
    linarith only [boundary_gaps.2.2.2.1]
  have h₁ : 16 ≤ (m : ℚ) := by exact_mod_cast hl
  have h₂ : (m : ℚ) ≤ 36 := by exact_mod_cast (show m ≤ 36 by omega)
  have hq := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  unfold F P
  linarith only [h₁, h₂, hq, (lossP_bounds m).2, (lossF_bounds m).1]
theorem P_lt_F (hm : 38 ≤ m) : P m < F m := by
  by_cases he : m = 38
  · subst m
    linarith only [boundary_gaps.2.2.2.2.1]
  have h : 39 ≤ (m : ℚ) := by exact_mod_cast (show 39 ≤ m by omega)
  unfold F P
  linarith only [h, sq_nonneg ((m : ℚ) - 39), (lossP_bounds m).1, (lossF_bounds m).2]
theorem T_lt_F (hl : 16 ≤ m) (hu : m ≤ 524 ∨ m = 526) : T m < F m := by
  rcases hu with hu | rfl
  · have h₁ : 16 ≤ (m : ℚ) := by exact_mod_cast hl
    have h₂ : (m : ℚ) ≤ 524 := by exact_mod_cast hu
    have hq := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
    unfold T F
    linarith only [hq, (lossF_bounds m).2, (lossT_bounds m).1]
  · linarith only [boundary_gaps.2.2.2.2.2.2]
theorem F_lt_T (hm : m = 525 ∨ 527 ≤ m) : F m < T m := by
  rcases hm with rfl | hm
  · linarith only [boundary_gaps.2.2.2.2.2.1]
  have h : 527 ≤ (m : ℚ) := by exact_mod_cast hm
  unfold F T
  linarith only [h, sq_nonneg ((m : ℚ) - 527), (lossF_bounds m).1, (lossT_bounds m).2]
theorem best_S_iff (hm : 16 ≤ m) : best m = S m ↔ m ≤ 34 ∨ m = 36 := by
  unfold best
  rw [le_antisymm_iff]
  simp only [max_le_iff, le_max_iff, le_refl, true_and, true_or, and_true]
  constructor
  · intro h
    by_contra hn
    exact (S_lt_P (m := m) (by omega)).not_ge h.1
  · intro h
    have hps : P m ≤ S m := by
      rcases h with h | rfl
      · exact (P_lt_S h).le
      · exact boundary_gaps.2.1.le
    have hfs := (F_lt_P hm (by omega)).le.trans hps
    exact ⟨hps, hfs, (T_lt_F hm (by omega)).le.trans hfs⟩
theorem best_P_iff (hm : 16 ≤ m) : best m = P m ↔ 35 ≤ m ∧ m ≤ 37 := by
  unfold best
  rw [le_antisymm_iff]
  simp only [max_le_iff, le_max_iff, le_refl, true_or, and_true, or_true]
  constructor
  · intro h
    constructor
    · by_contra hn
      exact (P_lt_S (m := m) (by omega)).not_ge h.1
    · by_contra hn
      exact (P_lt_F (m := m) (by omega)).not_ge h.2.1
  · intro h
    have hsp : S m ≤ P m := by
      by_cases he : m = 36
      · subst m
        exact boundary_gaps.2.1.ge
      · exact (S_lt_P (by omega)).le
    have hfp := (F_lt_P hm h.2).le
    exact ⟨hsp, hfp, (T_lt_F hm (by omega)).le.trans hfp⟩
theorem best_F_iff (hm : 16 ≤ m) :
    best m = F m ↔ (38 ≤ m ∧ m ≤ 524) ∨ m = 526 := by
  unfold best
  rw [le_antisymm_iff]
  simp only [max_le_iff, le_max_iff, le_refl, true_and, true_or, and_true, or_true]
  constructor
  · intro h
    have h₁ : ¬m ≤ 37 := fun h₁ => (F_lt_P hm h₁).not_ge h.1.2
    have h₂ : ¬(m = 525 ∨ 527 ≤ m) := fun h₂ => (F_lt_T h₂).not_ge h.2
    omega
  · intro h
    have hpf := (P_lt_F (m := m) (by omega)).le
    exact ⟨⟨(S_lt_P (by omega)).le.trans hpf, hpf⟩, (T_lt_F hm (by omega)).le⟩
theorem best_T_iff (hm : 16 ≤ m) : best m = T m ↔ m = 525 ∨ 527 ≤ m := by
  unfold best
  rw [le_antisymm_iff]
  simp only [max_le_iff, le_max_iff, le_refl, and_true, or_true]
  constructor
  · intro h
    by_contra hn
    exact (T_lt_F hm (by omega)).not_ge h.2
  · intro h
    have hft := (F_lt_T h).le
    have hpt := (P_lt_F (by omega)).le.trans hft
    exact ⟨⟨(S_lt_P (by omega)).le.trans hpt, hpt⟩, hft⟩
/-- All labels attaining the maximum, with both S and P counted at 36. -/
theorem maximizers (hm : 16 ≤ m) :
    (best m = S m ↔ m ≤ 34 ∨ m = 36) ∧
    (best m = P m ↔ 35 ≤ m ∧ m ≤ 37) ∧
    (best m = F m ↔ (38 ≤ m ∧ m ≤ 524) ∨ m = 526) ∧
    (best m = T m ↔ m = 525 ∨ 527 ≤ m) :=
  ⟨best_S_iff hm, best_P_iff hm, best_F_iff hm, best_T_iff hm⟩
/-- A tie for the maximum among the four candidate values occurs only at 36. -/
theorem tie_iff (hm : 16 ≤ m) :
    ((best m = S m ∧ best m = P m) ∨ (best m = S m ∧ best m = F m) ∨
     (best m = S m ∧ best m = T m) ∨ (best m = P m ∧ best m = F m) ∨
     (best m = P m ∧ best m = T m) ∨ (best m = F m ∧ best m = T m)) ↔ m = 36 := by
  simp only [best_S_iff hm, best_P_iff hm, best_F_iff hm, best_T_iff hm]
  omega
/-- Three additional comparisons control the nonmaximizing labels as well. -/
theorem F_vs_S (hm : 16 ≤ m) :
    (m ≤ 36 → F m < S m) ∧ (37 ≤ m → S m < F m) := by
  constructor
  · intro hu
    by_cases he : m = 36
    · subst m
      exact (F_lt_P hm (by decide)).trans_eq boundary_gaps.2.1
    have h₁ : 16 ≤ (m : ℚ) := by exact_mod_cast hm
    have h₂ : (m : ℚ) ≤ 35 := by exact_mod_cast (show m ≤ 35 by omega)
    have hq := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
    unfold F S
    linarith only [h₁, h₂, hq, (lossS_bounds m).2, (lossF_bounds m).1]
  · intro hl
    have h : 37 ≤ (m : ℚ) := by exact_mod_cast hl
    unfold F S
    linarith only [h, sq_nonneg ((m : ℚ) - 37), (lossS_bounds m).1, (lossF_bounds m).2]
theorem T_vs_S (hm : 16 ≤ m) :
    (m ≤ 46 → T m < S m) ∧ (47 ≤ m → S m < T m) := by
  constructor
  · intro hu
    have h₁ : 16 ≤ (m : ℚ) := by exact_mod_cast hm
    have h₂ : (m : ℚ) ≤ 46 := by exact_mod_cast hu
    have hq := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
    unfold T S
    linarith only [h₁, h₂, hq, (lossS_bounds m).2, (lossT_bounds m).1]
  · intro hl
    by_cases he : m = 47
    · subst m
      decide +kernel
    have h : 48 ≤ (m : ℚ) := by exact_mod_cast (show 48 ≤ m by omega)
    unfold T S
    linarith only [h, sq_nonneg ((m : ℚ) - 48), (lossS_bounds m).1, (lossT_bounds m).2]
theorem T_vs_P (hm : 16 ≤ m) :
    (m ≤ 55 → T m < P m) ∧ (56 ≤ m → P m < T m) := by
  constructor
  · intro hu
    by_cases he : m = 55
    · subst m
      decide +kernel
    have h₁ : 16 ≤ (m : ℚ) := by exact_mod_cast hm
    have h₂ : (m : ℚ) ≤ 54 := by exact_mod_cast (show m ≤ 54 by omega)
    have hq := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
    unfold T P
    linarith only [hq, (lossP_bounds m).2, (lossT_bounds m).1]
  · intro hl
    have h : 56 ≤ (m : ℚ) := by exact_mod_cast hl
    unfold T P
    linarith only [h, sq_nonneg ((m : ℚ) - 56), (lossP_bounds m).1, (lossT_bounds m).2]
/-- Even among the nonmaximizers there are no further coincidences. -/
theorem all_ties (hm : 16 ≤ m) :
    (S m = P m ↔ m = 36) ∧ S m ≠ F m ∧ S m ≠ T m ∧
    P m ≠ F m ∧ P m ≠ T m ∧ F m ≠ T m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro he
      have h₁ : ¬m ≤ 34 := fun h => (P_lt_S h).ne he.symm
      have h₂ : ¬(m = 35 ∨ 37 ≤ m) := fun h => (S_lt_P h).ne he
      omega
    · rintro rfl
      exact boundary_gaps.2.1.symm
  · by_cases h : m ≤ 36
    · exact ((F_vs_S hm).1 h).ne'
    · exact ((F_vs_S hm).2 (by omega)).ne
  · by_cases h : m ≤ 46
    · exact ((T_vs_S hm).1 h).ne'
    · exact ((T_vs_S hm).2 (by omega)).ne
  · by_cases h : m ≤ 37
    · exact (F_lt_P hm h).ne'
    · exact (P_lt_F (by omega)).ne
  · by_cases h : m ≤ 55
    · exact ((T_vs_P hm).1 h).ne'
    · exact ((T_vs_P hm).2 (by omega)).ne
  · by_cases h : m ≤ 524 ∨ m = 526
    · exact (T_lt_F hm h).ne'
    · exact (F_lt_T (by omega)).ne
end Kemeny.Switch
end SwitchSource
noncomputable section RoundingSource
/-! Integer minimization of the four active residual forms, with inactive lengths fixed. -/
namespace Kemeny.Rounding
open Kemeny.Switch
def balanced (a b : ℕ) : Prop := a ≤ b + 1 ∧ b ≤ a + 1
def diff (a b : ℕ) : ℚ := ((a : ℚ) - b) ^ 2
def parity (s : ℕ) : ℚ := (s % 2 : ℕ)
variable {m a b c d s : ℕ}
theorem balanced_diff (h : balanced a b) : diff a b = parity (a+b) := by
  unfold balanced at h
  unfold diff parity
  have hr : a = b ∨ a = b + 1 ∨ b = a + 1 := by omega
  rcases hr with rfl | rfl | rfl
  · rw [show (a+a)%2 = 0 by omega]
    simp
  · rw [show (b+1+b)%2 = 1 by omega]
    push_cast
    ring
  · rw [show (a+(a+1))%2 = 1 by omega]
    push_cast
    ring
theorem far_diff (h : ¬ balanced a b) : 4 ≤ diff a b := by
  unfold balanced at h
  unfold diff
  rcases (show a + 2 ≤ b ∨ b + 2 ≤ a by omega) with ha | hb
  · have hh : (a : ℚ) + 2 ≤ b := by exact_mod_cast ha
    nlinarith only [hh, sq_nonneg ((a : ℚ) + 2 - b)]
  · have hh : (b : ℚ) + 2 ≤ a := by exact_mod_cast hb
    nlinarith only [hh, sq_nonneg ((b : ℚ) + 2 - a)]
theorem pair_min (a b : ℕ) :
    parity (a+b) ≤ diff a b ∧ (diff a b = parity (a+b) ↔ balanced a b) := by
  by_cases h : balanced a b
  · simp [balanced_diff h, h]
  have hp : parity (a+b) ≤ 1 := by unfold parity; exact_mod_cast (show (a+b)%2 ≤ 1 by omega)
  have hl : parity (a+b) < diff a b := by linarith only [hp, far_diff h]
  exact ⟨hl.le, iff_of_false hl.ne' h⟩
def floorF (m : ℕ) : ℕ := 16 * m / 27 - 4
def target (m : ℕ) : ℚ := 16 * (m : ℚ) / 27 - 4
def B (m s : ℕ) : ℚ := 9 / 2 * ((s : ℚ) - target m)^2 + 5 / 6 * parity s
theorem target_eq (hm : 16 ≤ m) :
    target m = floorF m + ((16 * m % 27 : ℕ) : ℚ) / 27 := by
  have h : 27 * ((floorF m : ℚ) + 4) + (16 * m % 27 : ℕ) = 16 * (m : ℚ) := by
    exact_mod_cast (show 27 * (floorF m + 4) + 16 * m % 27 = 16 * m by unfold floorF; omega)
  unfold target
  linarith
theorem two_values (hm : 16 ≤ m) :
    lossF m = min (B m (floorF m)) (B m (floorF m + 1)) := by
  unfold lossF localF B parity
  rw [target_eq hm]
  unfold floorF
  push_cast
  congr 1 <;> ring
def ceilF (m : ℕ) : ℕ := (16 * m + 26) / 27 - 4
/-- In the integral case the floor and ceiling coincide. -/
theorem floor_ceil_min (hm : 16 ≤ m) :
    lossF m = min (B m (floorF m)) (B m (ceilF m)) := by
  rw [two_values hm]
  by_cases h : 16 * m % 27 = 0
  · have he : ceilF m = floorF m := by unfold ceilF floorF; omega
    have ht : target m = floorF m := by simp [target_eq hm, h]
    have hp : parity (floorF m) ≤ 1 := by
      unfold parity
      exact_mod_cast (show floorF m % 2 ≤ 1 by omega)
    have hp' : 0 ≤ parity (floorF m+1) := Nat.cast_nonneg _
    rw [he, min_self, min_eq_left_iff]
    unfold B
    rw [ht, Nat.cast_add, Nat.cast_one, sub_self, add_sub_cancel_left]
    linarith only [hp, hp']
  · rw [show ceilF m = floorF m + 1 by unfold ceilF floorF; omega]
theorem fork_tie (hm : 16 ≤ m) :
    B m (floorF m) = B m (floorF m + 1) ↔ m % 27 = 1 ∨ m % 27 = 26 := by
  have h : ∀ r : Fin 27, ∀ b : Fin 2,
      (9 / 2 * ((r.val : ℚ) / 27)^2 + 5 / 6 * b.val =
       9 / 2 * (1 - (r.val : ℚ) / 27)^2 + 5 / 6 * ((b.val+1)%2 : ℕ)) ↔
      (r.val = 16 ∧ b.val = 0) ∨ (r.val = 11 ∧ b.val = 1) := by decide +kernel
  have hr := h ⟨16*m%27, by omega⟩ ⟨floorF m % 2, by omega⟩
  simp only [Nat.mod_add_mod] at hr
  unfold B parity
  rw [target_eq hm, Nat.cast_add, Nat.cast_one, sub_add_cancel_left,
      show ∀ x : ℚ, (-x)^2 = x^2 by intro x; ring,
      show (floorF m : ℚ) + 1 - (floorF m + ((16*m%27 : ℕ) : ℚ)/27) =
        1 - ((16*m%27 : ℕ) : ℚ)/27 by ring, hr]
  unfold floorF
  omega
theorem outside (h₁ : s ≠ floorF m) (h₂ : s ≠ floorF m + 1) :
    lossF m < B m s := by
  have hsq : 1 ≤ ((s : ℚ) - target m)^2 := by
    rcases (show s + 1 ≤ floorF m ∨ floorF m + 2 ≤ s by omega) with h | h
    · have hq : 27 * ((s : ℚ) + 1 + 4) ≤ 16 * (m : ℚ) := by
        exact_mod_cast (show 27 * (s + 1 + 4) ≤ 16*m by unfold floorF at h; omega)
      have hu : (s : ℚ) + 1 ≤ target m := by unfold target; linarith only [hq]
      nlinarith only [hu, sq_nonneg ((s : ℚ) + 1 - target m)]
    · have hq : 16 * (m : ℚ) ≤ 27 * ((s : ℚ) + 3) := by
        exact_mod_cast (show 16*m ≤ 27 * (s+3) by unfold floorF at h; omega)
      have hu : target m + 1 ≤ (s : ℚ) := by unfold target; linarith only [hq]
      nlinarith only [hu, sq_nonneg (target m + 1 - s)]
  have hp : 0 ≤ parity s := Nat.cast_nonneg _
  unfold B
  linarith only [hsq, hp, (lossF_bounds m).2]
def optimalSum (m s : ℕ) : Prop :=
  (s = floorF m ∧ B m (floorF m) ≤ B m (floorF m + 1)) ∨
  (s = floorF m + 1 ∧ B m (floorF m + 1) ≤ B m (floorF m))
theorem B_min (hm : 16 ≤ m) (s : ℕ) :
    lossF m ≤ B m s ∧ (B m s = lossF m ↔ optimalSum m s) := by
  by_cases h₁ : s = floorF m
  · subst s
    rw [two_values hm]
    exact ⟨min_le_left _ _, by simp [optimalSum, eq_comm]⟩
  by_cases h₂ : s = floorF m + 1
  · subst s
    rw [two_values hm]
    exact ⟨min_le_right _ _, by simp [optimalSum, eq_comm]⟩
  have h := outside h₁ h₂
  exact ⟨h.le, iff_of_false h.ne' (by simp [optimalSum, h₁, h₂])⟩
def fork (m a b : ℕ) : ℚ :=
  9 / 2 * (((a+b : ℕ) : ℚ) - target m)^2 + 5 / 6 * diff a b
theorem fork_min (hm : 16 ≤ m) (a b : ℕ) :
    lossF m ≤ fork m a b ∧
    (fork m a b = lossF m ↔ balanced a b ∧ optimalSum m (a+b)) := by
  obtain ⟨h₁,h₂⟩ := B_min hm (a+b)
  obtain ⟨h₃,h₄⟩ := pair_min a b
  rw [← h₂, ← h₄]
  unfold B at *
  unfold fork
  exact ⟨by linarith, fun h => ⟨by linarith, by linarith⟩, fun h => by rw [h.1, h.2]⟩
theorem fork_feasible (hm : 17 ≤ m) (hs : optimalSum m s) :
    ∃ a b c : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧ a+b = s ∧ a+b+c+7 = m ∧ fork m a b = lossF m := by
  have hb : 6 ≤ s ∧ s + 10 ≤ m := by
    unfold optimalSum floorF at hs
    omega
  refine ⟨s/2, (s+1)/2, m-7-s, by omega, by omega, by omega, by omega, by omega, ?_⟩
  apply (fork_min (by omega : 16 ≤ m) _ _).2.mpr
  exact ⟨by unfold balanced; omega, by rwa [show s/2 + (s+1)/2 = s by omega]⟩
theorem fork_attains (hm : 17 ≤ m) :
    ∃ a b c : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧ a+b+c+7 = m ∧ fork m a b = lossF m := by
  have h : ∃ s, optimalSum m s := by
    rcases le_total (B m (floorF m)) (B m (floorF m+1)) with h | h
    · exact ⟨_, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨_, Or.inr ⟨rfl, h⟩⟩
  obtain ⟨s, hs⟩ := h
  obtain ⟨a,b,c,ha,hb,hc,_,ht,he⟩ := fork_feasible hm hs
  exact ⟨a,b,c,ha,hb,hc,ht,he⟩
theorem fork_two_sums (hm : 16 ≤ m) :
    (∃ s t, optimalSum m s ∧ optimalSum m t ∧ s ≠ t) ↔ m % 27 = 1 ∨ m % 27 = 26 := by
  rw [← fork_tie hm]
  constructor
  · rintro ⟨s,t,hs,ht,hne⟩
    rcases hs with ⟨hs, h⟩ | ⟨hs, h⟩ <;> rcases ht with ⟨ht,k⟩ | ⟨ht,k⟩
    · exact (hne (hs.trans ht.symm)).elim
    · exact le_antisymm h k
    · exact le_antisymm k h
    · exact (hne (hs.trans ht.symm)).elim
  · intro h
    exact ⟨_, _, Or.inl ⟨rfl,h.le⟩, Or.inr ⟨rfl,h.ge⟩, by omega⟩
def doubleTree (a b c d : ℕ) : ℚ :=
  3 / 4 * diff (a+b) (c+d) + 5 / 6 * (diff a b + diff c d)
theorem tree_parity (hs : a + b + 5 = m) (h : balanced a b) :
    lossT m = 3 / 4 * diff a b + 5 / 6 * (parity a + parity b) := by
  rw [balanced_diff h]
  unfold balanced at h
  unfold lossT parity
  rcases (show a = b ∨ a = b+1 ∨ b = a+1 by omega) with he|he|he <;>
    rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with ha|ha
  · rw [ha, show b%2=0 by omega, show (a+b)%2=0 by omega, show m%4=1 by omega]
    decide +kernel
  · rw [ha, show b%2=1 by omega, show (a+b)%2=0 by omega, show m%4=3 by omega]
    decide +kernel
  · rw [ha, show b%2=1 by omega, show (a+b)%2=1 by omega, show m%4=0 by omega]
    decide +kernel
  · rw [ha, show b%2=0 by omega, show (a+b)%2=1 by omega, show m%4=2 by omega]
    decide +kernel
  · rw [ha, show b%2=1 by omega, show (a+b)%2=1 by omega, show m%4=2 by omega]
    decide +kernel
  · rw [ha, show b%2=0 by omega, show (a+b)%2=1 by omega, show m%4=0 by omega]
    decide +kernel
theorem tree_min (hs : a+b+(c+d)+5 = m) :
    lossT m ≤ doubleTree a b c d ∧
    (doubleTree a b c d = lossT m ↔ balanced (a+b) (c+d) ∧ balanced a b ∧ balanced c d) := by
  by_cases h : balanced (a+b) (c+d)
  · obtain ⟨h₁,h₂⟩ := pair_min a b
    obtain ⟨h₃,h₄⟩ := pair_min c d
    rw [tree_parity hs h, ← h₂, ← h₄]
    unfold doubleTree
    exact ⟨by linarith, fun he => ⟨h,by linarith,by linarith⟩, fun he => by rw [he.2.1,he.2.2]⟩
  have h₁ : 0 ≤ diff a b := sq_nonneg _
  have h₂ : 0 ≤ diff c d := sq_nonneg _
  have hlt : lossT m < doubleTree a b c d := by
    unfold doubleTree
    linarith only [far_diff h, (lossT_bounds m).2, h₁, h₂]
  exact ⟨hlt.le, iff_of_false hlt.ne' (fun he => h he.1)⟩
theorem tree_attains (hm : 17 ≤ m) :
    ∃ a b c d : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧ 3 ≤ d ∧ a+b+(c+d)+5 = m ∧
      doubleTree a b c d = lossT m := by
  let x := (m-5)/2
  let y := (m-4)/2
  have ht : x/2 + (x+1)/2 + (y/2+(y+1)/2) + 5 = m := by unfold x y; omega
  refine ⟨x/2,(x+1)/2,y/2,(y+1)/2,?_,?_,?_,?_,ht,(tree_min ht).2.mpr ?_⟩
  all_goals try unfold balanced
  all_goals simp only [x,y]; omega
def path (a b : ℕ) : ℚ := 3 / 2 * diff a b
theorem path_min (hs : a+b+9 = m) :
    lossP m ≤ path a b ∧ (path a b = lossP m ↔ balanced a b) := by
  obtain ⟨hl,he⟩ := pair_min a b
  rw [← he]
  unfold lossP path
  rw [show m - 9 = a+b by omega]
  unfold parity at *
  exact ⟨by linarith, fun h => by linarith, fun h => by rw [h]⟩
theorem path_attains (hm : 16 ≤ m) :
    ∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ a+b+9 = m ∧ path a b = lossP m := by
  have ht : (m-9)/2 + (m-8)/2 + 9 = m := by omega
  exact ⟨_,_,by omega,by omega,ht,(path_min ht).2.mpr (by unfold balanced; omega)⟩
def excess (q x : ℕ) : ℚ := ((x : ℚ)-q) * ((x : ℚ)-q-1)
theorem excess_min (q x : ℕ) :
    0 ≤ excess q x ∧ (excess q x = 0 ↔ q ≤ x ∧ x ≤ q+1) := by
  unfold excess
  constructor
  · rcases (show x ≤ q ∨ q+1 ≤ x by omega) with h|h
    · have hq : (x : ℚ) ≤ q := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hq : (q : ℚ)+1 ≤ x := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  · rw [mul_eq_zero]
    have h₀ : (x : ℚ) - q = 0 ↔ x = q := by rw [sub_eq_zero]; exact_mod_cast Iff.rfl
    have h₁ : (x : ℚ) - q - 1 = 0 ↔ x = q+1 := by
      rw [sub_eq_zero, sub_eq_iff_eq_add']
      exact_mod_cast Iff.rfl
    rw [h₀,h₁]
    omega
def star (m a b c d : ℕ) : ℚ :=
  let t := ((m : ℚ)-4)/4
  2 * (((a : ℚ)-t)^2 + ((b : ℚ)-t)^2 + ((c : ℚ)-t)^2 + ((d : ℚ)-t)^2)
theorem star_min (hs : a+b+c+d+4 = m) :
    let q := (m-4)/4
    lossS m ≤ star m a b c d ∧
    (star m a b c d = lossS m ↔
      (q ≤ a ∧ a ≤ q+1) ∧ (q ≤ b ∧ b ≤ q+1) ∧ (q ≤ c ∧ c ≤ q+1) ∧ (q ≤ d ∧ d ≤ q+1)) := by
  intro q
  have hsum : (a : ℚ)+b+c+d+4 = m := by exact_mod_cast hs
  have hr : ((m%4 : ℕ) : ℚ) = (m : ℚ) - 4 - 4*q := by
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
    exact_mod_cast (show m%4 + 4*q + 4 = m by unfold q; omega)
  have hid : star m a b c d = lossS m +
      2 * (excess q a + excess q b + excess q c + excess q d) := by
    unfold star lossS excess
    dsimp
    rw [hr, ← hsum]
    ring
  obtain ⟨ha,ea⟩ := excess_min q a
  obtain ⟨hb,eb⟩ := excess_min q b
  obtain ⟨hc,ec⟩ := excess_min q c
  obtain ⟨hd,ed⟩ := excess_min q d
  rw [← ea, ← eb, ← ec, ← ed]
  refine ⟨by linarith, fun h => ⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  rintro ⟨h₁,h₂,h₃,h₄⟩
  linarith
theorem star_attains (hm : 16 ≤ m) :
    ∃ a b c d : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧ 3 ≤ d ∧ a+b+c+d+4 = m ∧
      star m a b c d = lossS m := by
  have ht : (m-4)/4 + (m-3)/4 + (m-2)/4 + (m-1)/4 + 4 = m := by omega
  exact ⟨_,_,_,_,by omega,by omega,by omega,by omega,ht,(star_min ht).2.mpr (by omega)⟩
end Kemeny.Rounding
end RoundingSource
noncomputable section BoundsSource
/- Scaled integer checks on the matrices supplied by the finite computation.
   The matrix identification and graph enumeration are separate obligations. -/
namespace Kemeny.Bounds
structure Row where
  tag : Nat
  b : List Nat
  h : List (List Nat)
  denom : Nat
  p : List Nat
  c : Nat
  t : Nat
def dot (x y : List Nat) : Nat := (List.zipWith (· * ·) x y).sum
/-- c and t have denominator D = denom * p.sum.
    Each tag encodes the concatenated edge pairs with a leading 1. -/
def top (tag c t D : Nat) : Bool :=
  if tag == 1000112132234354455 then 12*c == 79*D && 6*t == 107*D
  else if tag == 10001121422333444 then 81*c == 533*D && 6*t == 97*D
  else if tag == 1000112122334354455 then 81*c == 533*D && 3*t == 56*D
  else if tag == 100021113222333 then 2*c == 13*D && t == 12*D
  else if tag == 10004111422243334 then 2*c == 13*D && t == 14*D
  else 2*c <= 13*D && 32*c <= 179*D + 2*t
/-- At 18 the minimum triple, expressed as value, slope and leading
    coefficient, is (17038/15, 512/5, 2). -/
def bottom (tag i den a v slope : Nat) : Bool :=
  if tag == 1010102122334354545 && i == 4 then
    15*v == 17038*den && 5*slope == 512*den && a == 2*den
  else
    15*v > 17038*den && 5*slope >= 512*den && a >= 2*den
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
noncomputable section BoundPart0Source
namespace Kemeny.Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def row000 : Row := ⟨1000112132234354455, [3, 1, 1, 1, 3, 1, 1, 3, 3], [[15, 12, 14, 14, 20, 16, 16, 22, 22], [12, 6, 8, 8, 14, 10, 10, 16, 16], [14, 8, 6, 8, 12, 10, 10, 16, 16], [14, 8, 8, 6, 14, 8, 8, 14, 14], [20, 14, 12, 14, 15, 16, 16, 22, 22], [16, 10, 10, 8, 16, 6, 8, 12, 14], [16, 10, 10, 8, 16, 8, 6, 14, 12], [22, 16, 16, 14, 22, 12, 14, 15, 20], [22, 16, 16, 14, 22, 14, 12, 20, 15]], 3, [1, 0, 0, 0, 1, 0, 0, 1, 1], 79, 214⟩
theorem row000_ok : check row000 = true := by decide +kernel
end Kemeny.Bounds
end BoundPart0Source
noncomputable section BoundPart1Source
namespace Kemeny.Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def row001 : Row := ⟨10001121422333444, [3, 1, 1, 1, 3, 3, 1, 3], [[60, 48, 56, 56, 80, 92, 68, 77], [48, 24, 32, 32, 56, 68, 44, 53], [56, 32, 24, 32, 48, 68, 44, 53], [56, 32, 32, 24, 56, 60, 36, 45], [80, 56, 48, 56, 60, 92, 68, 77], [92, 68, 68, 60, 92, 60, 48, 69], [68, 44, 44, 36, 68, 48, 24, 45], [77, 53, 53, 45, 77, 69, 45, 48]], 12, [8, 0, 0, 0, 8, 11, 0, 0], 2132, 5238⟩
theorem row001_ok : check row001 = true := by decide +kernel
def row002 : Row := ⟨1000112122334354455, [3, 1, 1, 2, 1, 1, 1, 3, 3], [[30, 24, 32, 32, 30, 34, 34, 46, 46], [24, 12, 20, 20, 18, 22, 22, 34, 34], [32, 20, 21, 23, 20, 24, 24, 36, 36], [32, 20, 23, 21, 20, 24, 24, 36, 36], [30, 18, 20, 20, 12, 16, 16, 28, 28], [34, 22, 24, 24, 16, 12, 16, 24, 28], [34, 22, 24, 24, 16, 16, 12, 28, 24], [46, 34, 36, 36, 28, 24, 28, 30, 40], [46, 34, 36, 36, 28, 28, 24, 40, 30]], 6, [11, 0, 0, 0, 0, 0, 0, 8, 8], 1066, 3024⟩
theorem row002_ok : check row002 = true := by decide +kernel
def row003 : Row := ⟨100021113222333, [3, 1, 3, 1, 3, 1, 3], [[20, 16, 32, 24, 23, 20, 27], [16, 8, 24, 16, 15, 12, 19], [32, 24, 20, 16, 27, 20, 23], [24, 16, 16, 8, 19, 12, 15], [23, 15, 27, 19, 16, 15, 22], [20, 12, 20, 12, 15, 8, 15], [27, 19, 23, 15, 22, 15, 16]], 4, [1, 0, 1, 0, 0, 0, 0], 52, 96⟩
theorem row003_ok : check row003 = true := by decide +kernel
def row004 : Row := ⟨10004111422243334, [3, 1, 3, 1, 3, 1, 3, 1], [[5, 4, 7, 5, 7, 5, 7, 5], [4, 2, 5, 3, 5, 3, 5, 3], [7, 5, 5, 4, 7, 5, 7, 5], [5, 3, 4, 2, 5, 3, 5, 3], [7, 5, 7, 5, 5, 4, 7, 5], [5, 3, 5, 3, 4, 2, 5, 3], [7, 5, 7, 5, 7, 5, 5, 4], [5, 3, 5, 3, 5, 3, 4, 2]], 1, [1, 0, 1, 0, 1, 0, 1, 0], 26, 56⟩
theorem row004_ok : check row004 = true := by decide +kernel
def row005 : Row := ⟨10001121224333444, [3, 1, 1, 2, 1, 3, 1, 3], [[60, 48, 64, 64, 60, 96, 72, 81], [48, 24, 40, 40, 36, 72, 48, 57], [64, 40, 42, 46, 40, 76, 52, 61], [64, 40, 46, 42, 40, 76, 52, 61], [60, 36, 40, 40, 24, 60, 36, 45], [96, 72, 76, 76, 60, 60, 48, 69], [72, 48, 52, 52, 36, 48, 24, 45], [81, 57, 61, 61, 45, 69, 45, 48]], 12, [1, 0, 0, 0, 0, 1, 0, 0], 156, 348⟩
theorem row005_ok : check row005 = true := by decide +kernel
def row006 : Row := ⟨1000112122334344555, [3, 1, 1, 2, 1, 1, 2, 1, 3], [[30, 24, 32, 32, 30, 38, 38, 36, 48], [24, 12, 20, 20, 18, 26, 26, 24, 36], [32, 20, 21, 23, 20, 28, 28, 26, 38], [32, 20, 23, 21, 20, 28, 28, 26, 38], [30, 18, 20, 20, 12, 20, 20, 18, 30], [38, 26, 28, 28, 20, 21, 23, 20, 32], [38, 26, 28, 28, 20, 23, 21, 20, 32], [36, 24, 26, 26, 18, 20, 20, 12, 24], [48, 36, 38, 38, 30, 32, 32, 24, 30]], 6, [1, 0, 0, 0, 0, 0, 0, 0, 1], 78, 204⟩
theorem row006_ok : check row006 = true := by decide +kernel
def row007 : Row := ⟨100031113222333, [3, 1, 3, 1, 3, 1, 3], [[75, 60, 108, 78, 108, 78, 86], [60, 30, 78, 48, 78, 48, 56], [108, 78, 75, 60, 108, 78, 86], [78, 48, 60, 30, 78, 48, 56], [108, 78, 108, 78, 75, 60, 86], [78, 48, 78, 48, 60, 30, 56], [86, 56, 86, 56, 86, 56, 55]], 15, [1, 0, 1, 0, 1, 0, 0], 291, 648⟩
theorem row007_ok : check row007 = true := by decide +kernel
def row008 : Row := ⟨10001141422243334, [3, 1, 1, 2, 3, 1, 3, 1], [[100, 80, 104, 104, 145, 105, 145, 105], [80, 40, 64, 64, 105, 65, 105, 65], [104, 64, 64, 72, 109, 69, 109, 69], [104, 64, 72, 64, 109, 69, 109, 69], [145, 105, 109, 109, 100, 80, 140, 100], [105, 65, 69, 69, 80, 40, 100, 60], [145, 105, 109, 109, 140, 100, 100, 80], [105, 65, 69, 69, 100, 60, 80, 40]], 20, [10, 0, 0, 0, 9, 0, 9, 0], 3610, 9248⟩
theorem row008_ok : check row008 = true := by decide +kernel
def row009 : Row := ⟨1000112132324354455, [3, 1, 1, 1, 1, 1, 1, 3, 3], [[45, 36, 46, 46, 48, 46, 46, 64, 64], [36, 18, 28, 28, 30, 28, 28, 46, 46], [46, 28, 27, 31, 31, 28, 30, 46, 48], [46, 28, 31, 27, 31, 30, 28, 48, 46], [48, 30, 31, 31, 27, 28, 28, 46, 46], [46, 28, 28, 30, 28, 18, 28, 36, 46], [46, 28, 30, 28, 28, 28, 18, 46, 36], [64, 46, 46, 48, 46, 36, 46, 45, 64], [64, 46, 48, 46, 46, 46, 36, 64, 45]], 9, [1, 0, 0, 0, 0, 0, 0, 1, 1], 173, 468⟩
theorem row009_ok : check row009 = true := by decide +kernel
def row010 : Row := ⟨10001141422233434, [3, 1, 1, 2, 3, 1, 1, 2], [[50, 40, 52, 52, 75, 55, 57, 57], [40, 20, 32, 32, 55, 35, 37, 37], [52, 32, 32, 36, 57, 37, 39, 39], [52, 32, 36, 32, 57, 37, 39, 39], [75, 55, 57, 57, 50, 40, 52, 52], [55, 35, 37, 37, 40, 20, 32, 32], [57, 37, 39, 39, 52, 32, 32, 36], [57, 37, 39, 39, 52, 32, 36, 32]], 10, [1, 0, 0, 0, 1, 0, 0, 0], 125, 312⟩
theorem row010_ok : check row010 = true := by decide +kernel
def row011 : Row := ⟨100011313222333, [3, 1, 1, 2, 3, 1, 3], [[1050, 840, 1080, 1080, 1554, 1134, 1246], [840, 420, 660, 660, 1134, 714, 826], [1080, 660, 645, 735, 1164, 744, 856], [1080, 660, 735, 645, 1164, 744, 856], [1554, 1134, 1164, 1164, 1050, 840, 1204], [1134, 714, 744, 744, 840, 420, 784], [1246, 826, 856, 856, 1204, 784, 770]], 210, [1, 0, 0, 0, 1, 0, 0], 2604, 5604⟩
theorem row011_ok : check row011 = true := by decide +kernel
def row012 : Row := ⟨1000211122222, [3, 1, 3, 1, 3, 3], [[60, 48, 88, 64, 69, 69], [48, 24, 64, 40, 45, 45], [88, 64, 60, 48, 69, 69], [64, 40, 48, 24, 45, 45], [69, 45, 69, 45, 42, 50], [69, 45, 69, 45, 50, 42]], 12, [1, 0, 1, 0, 0, 0], 148, 264⟩
theorem row012_ok : check row012 = true := by decide +kernel
def row013 : Row := ⟨100021113232323, [3, 1, 3, 1, 1, 2, 2], [[30, 24, 44, 32, 33, 33, 33], [24, 12, 32, 20, 21, 21, 21], [44, 32, 30, 24, 33, 33, 33], [32, 20, 24, 12, 21, 21, 21], [33, 21, 33, 21, 20, 23, 23], [33, 21, 33, 21, 23, 20, 23], [33, 21, 33, 21, 23, 23, 20]], 6, [1, 0, 1, 0, 0, 0, 0], 74, 152⟩
theorem row013_ok : check row013 = true := by decide +kernel
def row014 : Row := ⟨1000112132324344555, [3, 1, 1, 1, 1, 1, 1, 1, 3], [[120, 96, 124, 124, 134, 132, 132, 128, 176], [96, 48, 76, 76, 86, 84, 84, 80, 128], [124, 76, 75, 85, 90, 87, 89, 84, 132], [124, 76, 85, 75, 90, 89, 87, 84, 132], [134, 86, 90, 90, 84, 90, 90, 86, 134], [132, 84, 87, 89, 90, 75, 85, 76, 124], [132, 84, 89, 87, 90, 85, 75, 76, 124], [128, 80, 84, 84, 86, 76, 76, 48, 96], [176, 128, 132, 132, 134, 124, 124, 96, 120]], 24, [1, 0, 0, 0, 0, 0, 0, 0, 1], 296, 664⟩
theorem row014_ok : check row014 = true := by decide +kernel
def row015 : Row := ⟨10001121424243334, [3, 1, 1, 1, 1, 2, 3, 1], [[575, 460, 590, 590, 648, 648, 840, 610], [460, 230, 360, 360, 418, 418, 610, 380], [590, 360, 350, 400, 428, 428, 630, 400], [590, 360, 400, 350, 438, 438, 620, 390], [648, 418, 428, 438, 398, 444, 638, 408], [648, 418, 428, 438, 444, 398, 638, 408], [840, 610, 630, 620, 638, 638, 575, 460], [610, 380, 400, 390, 408, 408, 460, 230]], 115, [1, 0, 0, 0, 0, 0, 1, 0], 1415, 2954⟩
theorem row015_ok : check row015 = true := by decide +kernel
def row016 : Row := ⟨100031113232323, [3, 1, 3, 1, 1, 2, 2], [[175, 140, 252, 182, 198, 198, 198], [140, 70, 182, 112, 128, 128, 128], [252, 182, 175, 140, 198, 198, 198], [182, 112, 140, 70, 128, 128, 128], [198, 128, 198, 128, 120, 135, 135], [198, 128, 198, 128, 135, 120, 135], [198, 128, 198, 128, 135, 135, 120]], 35, [1, 0, 1, 0, 0, 0, 0], 427, 730⟩
theorem row016_ok : check row016 = true := by decide +kernel
def row017 : Row := ⟨10001121423243344, [3, 1, 1, 1, 1, 1, 3, 3], [[210, 168, 212, 212, 216, 224, 300, 257], [168, 84, 128, 128, 132, 140, 216, 173], [212, 128, 120, 140, 128, 140, 212, 179], [212, 128, 140, 120, 140, 144, 224, 171], [216, 132, 128, 140, 84, 128, 168, 173], [224, 140, 140, 144, 128, 120, 212, 171], [300, 216, 212, 224, 168, 212, 210, 257], [257, 173, 179, 171, 173, 171, 257, 168]], 42, [89, 0, 0, 0, 0, 0, 89, 4], 46418, 89852⟩
theorem row017_ok : check row017 = true := by decide +kernel
def row018 : Row := ⟨1000112132424343555, [3, 1, 1, 1, 1, 2, 1, 1, 3], [[105, 84, 106, 106, 122, 122, 112, 108, 150], [84, 42, 64, 64, 80, 80, 70, 66, 108], [106, 64, 60, 70, 79, 79, 72, 70, 112], [106, 64, 70, 60, 83, 83, 70, 64, 106], [122, 80, 79, 83, 78, 85, 79, 80, 122], [122, 80, 79, 83, 85, 78, 79, 80, 122], [112, 70, 72, 70, 79, 79, 60, 64, 106], [108, 66, 70, 64, 80, 80, 64, 42, 84], [150, 108, 112, 106, 122, 122, 106, 84, 105]], 21, [1, 0, 0, 0, 0, 0, 0, 0, 1], 255, 552⟩
theorem row018_ok : check row018 = true := by decide +kernel
def row019 : Row := ⟨10001121322343444, [3, 1, 1, 1, 3, 1, 2, 3], [[75, 60, 70, 70, 100, 88, 88, 100], [60, 30, 40, 40, 70, 58, 58, 70], [70, 40, 30, 40, 60, 58, 58, 70], [70, 40, 40, 30, 70, 48, 48, 60], [100, 70, 60, 70, 75, 88, 88, 100], [88, 58, 58, 48, 88, 48, 54, 63], [88, 58, 58, 48, 88, 54, 48, 63], [100, 70, 70, 60, 100, 63, 63, 60]], 15, [8, 0, 0, 0, 8, 0, 0, 5], 1900, 4062⟩
theorem row019_ok : check row019 = true := by decide +kernel
def row020 : Row := ⟨100021112232333, [3, 1, 3, 1, 1, 2, 3], [[40, 32, 56, 40, 43, 43, 50], [32, 16, 40, 24, 27, 27, 34], [56, 40, 40, 32, 43, 43, 50], [40, 24, 32, 16, 27, 27, 34], [43, 27, 43, 27, 24, 28, 33], [43, 27, 43, 27, 28, 24, 33], [50, 34, 50, 34, 33, 33, 32]], 8, [9, 0, 9, 0, 0, 0, 2], 964, 1736⟩
theorem row020_ok : check row020 = true := by decide +kernel
def row021 : Row := ⟨10004111423232434, [3, 1, 3, 1, 1, 2, 1, 1], [[120, 96, 168, 120, 143, 143, 129, 129], [96, 48, 120, 72, 95, 95, 81, 81], [168, 120, 120, 96, 143, 143, 129, 129], [120, 72, 96, 48, 95, 95, 81, 81], [143, 95, 143, 95, 90, 98, 92, 92], [143, 95, 143, 95, 98, 90, 92, 92], [129, 81, 129, 81, 92, 92, 72, 84], [129, 81, 129, 81, 92, 92, 84, 72]], 24, [1, 0, 1, 0, 0, 0, 0, 0], 288, 420⟩
theorem row021_ok : check row021 = true := by decide +kernel
def row022 : Row := ⟨100011213223333, [3, 1, 1, 1, 3, 3, 3], [[75, 60, 70, 70, 100, 96, 96], [60, 30, 40, 40, 70, 66, 66], [70, 40, 30, 40, 60, 66, 66], [70, 40, 40, 30, 70, 56, 56], [100, 70, 60, 70, 75, 96, 96], [96, 66, 66, 56, 96, 55, 64], [96, 66, 66, 56, 96, 64, 55]], 15, [73, 0, 0, 0, 73, 17, 17], 16039, 25050⟩
theorem row022_ok : check row022 = true := by decide +kernel
end Kemeny.Bounds
end BoundPart1Source
noncomputable section CapsSource
namespace Kemeny.Bounds
def idot (x y : List Int) : Int := (List.zipWith (· * ·) x y).sum
/-- Stationary face witnesses for the four cores.
    Scale q by 12, D(q) by 12, the active block of H by 3. -/
def face (r : Row) (q : List Int) (loss : Int) (block : List (List Nat)) : Bool :=
  let d := r.denom
  let p := r.p.sum
  let I := List.range r.b.length
  let S := I.filter fun i => r.p[i]?.getD 0 != 0
  let hq := r.h.map (fun a => idot (a.map Int.ofNat) q)
  let hp := r.h.map (dot r.p)
  q.length == r.b.length && q.sum == 0 && idot hq q + 12*(d : Int)*loss == 0 &&
    S.map (fun i => S.map (fun j => 3*entryAt r.h i j)) ==
      block.map (fun a => a.map (· * d)) &&
    I.all fun i =>
      let g : Int := 2*((r.c : Int) - (hp[i]?.getD 0 : Nat))
      let w : Int := -12*(r.t : Int) - 2*(p : Int)*(hq[i]?.getD 0)
      if r.p[i]?.getD 0 == 0 then
        q[i]?.getD 0 == 12*(r.b[i]?.getD 0 : Nat) &&
          0 <= g && 192*g+w >= 204*(p : Int)*d
      else g == 0 && w == 0
where
  entryAt (h : List (List Nat)) (i j : Nat) := (h[i]?.getD [])[j]?.getD 0
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem stationary_faces :
    face row000 [-15,12,12,12,-15,12,12,-15,-15] 81
      [[15,20,22,22],[20,15,22,22],[22,22,15,20],[22,22,20,15]] = true ∧
    face row001 [-24,12,12,12,-24,-36,12,36] 366
      [[15,20,23],[20,15,23],[23,23,15]] = true ∧
    face row003 [-54,12,-54,12,36,12,36] 894 [[15,24],[24,15]] = true ∧
    face row004 [-12,12,-12,12,-12,12,-12,12] 48
      [[15,21,21,21],[21,15,21,21],[21,21,15,21],[21,21,21,15]] = true := by
  decide +kernel
open Kemeny.Switch
theorem discard106 {m : ℕ} (hm : 16 ≤ m) {c t : ℚ}
    (hc : c ≤ 13 / 2) (ht : 16*c - t ≤ 179 / 2) :
    c*(m : ℚ)^2 - t*m < S m := by
  have h : (16 : ℚ) ≤ m := by exact_mod_cast hm
  have h' : c*m-t ≤ 13*(m : ℚ)/2 - 29/2 := by
    nlinarith only [ht, mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h)]
  unfold S
  nlinarith only [h, (lossS_bounds m).2, mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg m)]
theorem discardE {m : ℕ} (hm : 16 ≤ m) :
    533*(m : ℚ)^2 / 81 - 56*m/3 < max (S m) (F m) := by
  by_cases he : m = 16
  · subst m
    apply lt_of_lt_of_le _ (le_max_left _ _)
    decide +kernel
  · have h : (17 : ℚ) ≤ m := by exact_mod_cast (show 17 ≤ m by omega)
    apply lt_of_lt_of_le _ (le_max_right _ _)
    unfold F
    linarith only [h,(lossF_bounds m).2]
end Kemeny.Bounds
end CapsSource
noncomputable section InverseSource
namespace Kemeny.Bounds
/-- M = scale F + shift J is nonnegative.  Consecutive positions
    2i, 2i+1 are opposite darts, recorded by their tails. -/
structure Witness where
  tails : List Nat
  scale : Nat
  shift : Nat
  M : List (List Nat)
def entry (m : List (List Nat)) (i j : Nat) := (m[i]?.getD [])[j]?.getD 0
def rev (i : Nat) := if i % 2 == 0 then i+1 else i-1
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
noncomputable section CoreCodeSource
namespace Kemeny.CoreCode
open Strand Doubling PairEdges
variable {A V B W : Type} {G : DartGraph A V} {H : DartGraph B W}
theorem iso_connected (φ : Iso G H) (hg : G.Connected) : H.Connected := by
  intro i j
  obtain ⟨a,rfl⟩ := φ.toDart.surjective i
  obtain ⟨b,rfl⟩ := φ.toDart.surjective j
  suffices ∀ v, Subdivide.route G (G.tail a) v → ∀ d, G.tail d = v →
      Subdivide.route H (H.tail (φ.toDart a)) (H.tail (φ.toDart d)) from this _ (hg a b) b rfl
  intro v h
  induction h with
  | refl =>
    intro d e
    rw [(φ.tails _ _).mp e]
    exact .refl
  | tail _ t ih =>
    obtain ⟨k,rfl,rfl⟩ := t
    intro d e
    exact Relation.ReflTransGen.tail (ih k rfl) ⟨φ.toDart k,rfl,by
      rw [← φ.rev]; exact (φ.tails _ _).mp e.symm⟩
theorem iso_min [Fintype A] [Fintype B] [DecidableEq V] [DecidableEq W]
    (φ : Iso G H) (hg : G.MinThree) : H.MinThree := by
  intro d
  obtain ⟨i,rfl⟩ := φ.toDart.surjective d
  rw [← φ.degree]
  exact hg _
def invert (φ : Iso G H) : Iso H G where
  toDart := φ.toDart.symm
  rev i := by
    obtain ⟨a,rfl⟩ := φ.toDart.surjective i
    rw [← φ.rev,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  tails i j := by
    rw [φ.tails,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
def join {T U : Type} {K : DartGraph T U} (φ : Iso G H) (ψ : Iso H K) : Iso G K where
  toDart := φ.toDart.trans ψ.toDart
  rev i := by simp only [Equiv.trans_apply,φ.rev,ψ.rev]
  tails i j := (φ.tails i j).trans (ψ.tails _ _)
def pairedCore {I : Type} (f : Dart I → V) : DartGraph (Dart I) V where
  tail := f
  rev := Equiv.prodCongr (Equiv.refl _) (⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩ : Bool ≃ Bool)
  invol := by rintro ⟨d,b⟩; cases b <;> rfl
  fixedFree := by rintro ⟨d,b⟩ h; cases b <;> cases h
/-- Upper bound on the number of edge labels. -/
abbrev Raw (r : ℕ) := Σ k : Fin (3*r+1), Dart (Fin k.val) → Finset (Dart (Fin k.val))
variable {r : ℕ}
abbrev base (c : Raw r) := pairedCore c.2
def valid (c : Raw r) := 0 < c.1.val ∧ (base c).MinThree ∧ (base c).Connected ∧
  (vertices (base c)).card + r = c.1.val + 1
abbrev Code (r : ℕ) := {c : Raw r // valid c}
abbrev Ed (c : Code r) := Fin c.val.1.val
abbrev gr (c : Code r) := base c.val
instance finiteCodes (r : ℕ) : Fintype (Code r) := by
  classical
  exact Fintype.ofFinite _
instance nonemptyEdges (c : Code r) : Nonempty (Ed c) :=
  ⟨⟨0,c.prop.1⟩⟩
theorem rev (c : Code r) (d : Dart (Ed c)) : ((gr c).rev d).1 = d.1 := rfl
variable {I : Type} [Fintype I] [DecidableEq V] (C : DartGraph (Dart I) V)
def labels {k : ℕ} (σ : I ≃ Fin k) (d : Dart (Fin k)) : Finset (Dart (Fin k)) :=
  Finset.univ.filter (fun i => C.tail (σ.symm i.1,i.2) = C.tail (σ.symm d.1,d.2))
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
theorem encode (hr : ∀ d, C.rev d = (d.1,!d.2)) (hm : C.MinThree) (hc : C.Connected)
    (h0 : 0 < Fintype.card I) (h : Fintype.card I ≤ 3*r)
    (he : (vertices C).card + r = Fintype.card I + 1) :
    ∃ c : Code r, ∃ σ : I ≃ Ed c, ∃ φ : Iso C (gr c), ∀ d, φ.toDart d = (σ d.1,d.2) := by
  let σ := Fintype.equivFin I
  let f : Raw r := ⟨⟨_,Nat.lt_succ_of_le h⟩,labels C σ⟩
  let φ : Iso C (base f) := encodeIso C σ hr
  have val : valid f := ⟨h0,iso_min φ hm,iso_connected φ hc,by rw [← φ.count]; exact he⟩
  exact ⟨⟨f,val⟩,σ,φ,fun _ => rfl⟩
variable [Fintype A] {P : DartGraph A V}
theorem covers {m : ℕ} (hr : 2 ≤ r) (hm : Fintype.card A = 2*m)
    (hn : m + 1 = Fintype.card V + r) (hd : MinTwo P) (hc : P.Connected) :
    ∃ c : Code r, Nonempty (Iso (gr c) (core hd)) := by
  let Y := pairGraph (core hd)
  have hb := size_bounds hd hm hn
  have hz := count (core hd)
  have he : (vertices Y).card = (vertices P).card := by
    rw [(pairIso (core hd)).count,vertex_core]
  obtain ⟨c,_,φ,_⟩ := encode Y (fun _ => rfl) (paired_min _ (core_min hd))
    (paired_conn _ (core_conn hd hc)) (by omega) (r:=r) (by omega) (by omega)
  exact ⟨c,⟨join (invert φ) (pairIso (core hd))⟩⟩
end Kemeny.CoreCode
end CoreCodeSource
noncomputable section IndexRowSource
namespace Kemeny.Four
open Bounds Doubling CoreCode DartGraph
abbrev E (r : Row) := Fin r.b.length
def readAt (l : List ℕ) (i : ℕ) := l[i]?.getD 0
def flat {k : ℕ} (d : Dart (Fin k)) : ℕ := 2*d.1.val + d.2.toNat
def model (r : Row) (w : Witness) : DartGraph (Dart (E r)) ℕ :=
  pairedCore (fun d => readAt w.tails (flat d))
theorem flat_inj {k : ℕ} : Function.Injective (@flat k) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c <;> simp [flat] at h ⊢ <;> omega
theorem flip {r : Row} {w : Witness} (d : Dart (E r)) :
    flat ((model r w).rev d) = Bounds.rev (flat d) := by
  rcases d with ⟨i,b⟩
  change flat (i,!b) = _
  cases b <;> simp [flat,Bounds.rev]
variable {r : Row} {w : Witness}
abbrev q (w : Witness) := w.tails.length
def after (w : Witness) (i : ℕ) := (List.range (q w)).filter fun j =>
  readAt w.tails j == readAt w.tails (Bounds.rev i) && j != Bounds.rev i
def out (r : Row) (w : Witness) (d : Dart (E r)) :=
  ((model r w).outgoing ((model r w).tail ((model r w).rev d))).erase ((model r w).rev d)
theorem flat_lt (h : q w = 2*r.b.length) (d : Dart (E r)) : flat d < q w := by
  have hi : d.1.val < r.b.length := d.1.isLt
  rw [h,flat]
  cases d.2 <;> simp; omega
theorem flat_onto (h : q w = 2*r.b.length) (i) (hi : i < q w) :
    ∃ d : Dart (E r), flat d = i := by
  let j : E r := ⟨i/2,by omega⟩
  by_cases e : i % 2 = 0
  · exact ⟨(j,false),by simp [flat,j]; omega⟩
  exact ⟨(j,true),by simp [flat,j]; omega⟩
theorem after_mem (h : q w = 2*r.b.length) (a b : Dart (E r)) :
    flat b ∈ after w (flat a) ↔ b ∈ out r w a := by
  have eq : flat b = Bounds.rev (flat a) ↔ b = (model r w).rev a := by
    rw [← flip (w:=w) (r:=r),flat_inj.eq_iff]
  simp only [after,List.mem_filter,List.mem_range,flat_lt h, true_and,Bool.and_eq_true,
    beq_iff_eq,bne_iff_ne,ne_eq,eq,out,Finset.mem_erase,outgoing,Finset.mem_filter,
    Finset.mem_univ]
  rw [← flip (r:=r) (w:=w),and_comm]
  rfl
theorem length_after (h : q w = 2*r.b.length) (a : Dart (E r)) :
    (after w (flat a)).length = (out r w a).card := by
  rw [← List.toFinset_card_of_nodup (show (after w (flat a)).Nodup from List.nodup_range.filter _)]
  symm
  apply Finset.card_bij (fun b _ => flat b)
  · exact fun b hb => List.mem_toFinset.mpr ((after_mem h a b).mpr hb)
  · exact fun _ _ _ _ e => flat_inj e
  intro i hi
  have t := List.mem_toFinset.mp hi
  obtain ⟨d,rfl⟩ := flat_onto h i (List.mem_range.mp (List.mem_filter.mp t).1)
  exact ⟨d,(after_mem h a d).mp t,rfl⟩
theorem sum_after (h : q w = 2*r.b.length) (a : Dart (E r)) (f : ℕ → ℕ) :
    ((after w (flat a)).map f).sum = ∑ b ∈ out r w a, f (flat b) := by
  rw [← List.sum_toFinset f (show (after w (flat a)).Nodup from List.nodup_range.filter _)]
  symm
  apply Finset.sum_bij (fun b _ => flat b)
  · exact fun b hb => List.mem_toFinset.mpr ((after_mem h a b).mpr hb)
  · exact fun _ _ _ _ e => flat_inj e
  · intro i hi
    have t := List.mem_toFinset.mp hi
    obtain ⟨d,rfl⟩ := flat_onto h i (List.mem_range.mp (List.mem_filter.mp t).1)
    exact ⟨d,(after_mem h a d).mp t,rfl⟩
  exact fun _ _ => rfl
theorem sum_flat (h : q w = 2*r.b.length) (f : ℕ → ℕ) :
    ((List.range (q w)).map f).sum = ∑ d : Dart (E r), f (flat d) := by
  rw [← List.sum_toFinset f List.nodup_range]
  symm
  apply Finset.sum_bij (fun b _ => flat b)
  · exact fun b _ => List.mem_toFinset.mpr (List.mem_range.mpr (flat_lt h b))
  · exact fun _ _ _ _ e => flat_inj e
  · intro i hi
    obtain ⟨d,rfl⟩ := flat_onto h i (List.mem_range.mp (List.mem_toFinset.mp hi))
    exact ⟨d,Finset.mem_univ _,rfl⟩
  exact fun _ _ => rfl
end Kemeny.Four
end IndexRowSource
noncomputable section MatrixProofSource
namespace Kemeny.Four
open Bounds Doubling FirstHit DartGraph
variable {r : Row} {w : Witness}
def rawM (r : Row) (w : Witness) (a b : Dart (E r)) := entry w.M (flat a) (flat b)
def inverse (r : Row) (w : Witness) (a b : Dart (E r)) : ℝ :=
  ((rawM r w a b : ℝ) - w.shift) / w.scale
variable (h : checkMatrix r w = true)
include h
theorem sizes : 0 < w.scale ∧ q w = 2*r.b.length ∧ 0 < q w := by
  simp only [checkMatrix,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨e,f⟩,g⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := h
  exact ⟨e,f,g⟩
theorem numeric (a b : Dart (E r)) :
    let n := (out r w a).card
    2 ≤ n ∧ q w * n * rawM r w a b + n*w.scale =
      q w * (∑ k ∈ out r w a, rawM r w k b) + if a = b then q w * n * w.scale else 0 := by
  obtain ⟨_,e,_⟩ := sizes h
  simp only [checkMatrix,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨p,t⟩ := h.1.1.2 (flat a) (List.mem_range.mpr (flat_lt e a))
  have u := t (flat b) (List.mem_range.mpr (flat_lt e b))
  change 2 ≤ (after w (flat a)).length at p
  change q w * (after w (flat a)).length * rawM r w a b +
      (after w (flat a)).length*w.scale =
    q w * ((after w (flat a)).map (fun k => entry w.M k (flat b))).sum +
      if flat a = flat b then q w * (after w (flat a)).length * w.scale else 0 at u
  rw [length_after e] at p
  simp only [length_after e,sum_after e,flat_inj.eq_iff] at u
  exact ⟨p,u⟩
theorem column (b : Dart (E r)) :
    ∑ a, rawM r w a b = w.scale + q w * w.shift := by
  have e := (sizes h).2.1
  simp only [checkMatrix,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  exact (sum_flat e (fun i => entry w.M i (flat b))).symm.trans
    (h.1.2 (flat b) (List.mem_range.mpr (flat_lt e b)))
theorem dimension : Fintype.card (Dart (E r)) = q w := by
  rw [(sizes h).2.1]
  simp [Dart,E,mul_comm]
omit h in
theorem out_card (a : Dart (E r)) :
    (out r w a).card + 1 = (model r w).degree ((model r w).tail ((model r w).rev a)) := by
  unfold out degree
  exact Finset.card_erase_add_one (by simp [outgoing])
theorem min_three : (model r w).MinThree := by
  intro a
  have x := (numeric h ((model r w).rev a) a).1
  have y := out_card (r:=r) (w:=w) ((model r w).rev a)
  rw [(model r w).invol] at y
  omega
omit h in
theorem sum_over (a : Dart (E r)) (f : Dart (E r) → ℝ) :
    ∑ k ∈ out r w a, (f k - w.shift) / w.scale =
      ((∑ k ∈ out r w a, f k) - (out r w a).card * (w.shift : ℝ)) / w.scale := by
  simp [← Finset.sum_div,Finset.sum_sub_distrib]
theorem unit_col (b : Dart (E r)) : ∑ a, inverse r w a b = 1 := by
  have hp : (w.scale : ℝ) ≠ 0 := by exact_mod_cast (sizes h).1.ne'
  simp only [inverse,← Finset.sum_div,Finset.sum_sub_distrib,← Nat.cast_sum,column h,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,dimension h,Nat.cast_add,Nat.cast_mul,
    Nat.cast_id]
  simp [hp]
omit h in
theorem kernel_row_sum (a b : Dart (E r)) :
    act (model r w).kernel (fun i => inverse r w i b) a =
    (((∑ k ∈ out r w a, rawM r w k b : ℕ) : ℝ) - (out r w a).card * (w.shift : ℝ)) /
      w.scale / (out r w a).card := by
  have e : ((model r w).degree ((model r w).tail ((model r w).rev a)) : ℝ) - 1 =
      (out r w a).card := by rw [← out_card (r:=r) (w:=w)]; push_cast; ring
  have eq : Finset.univ.filter (fun k => k ∈ out r w a) = out r w a := by ext; simp
  change (∑ k, (if k ∈ out r w a then
    1 / (((model r w).degree ((model r w).tail ((model r w).rev a)) : ℝ)-1) else 0) *
    inverse r w k b) = _
  simp only [ite_mul,zero_mul,e]
  rw [← Finset.sum_filter,eq,← Finset.mul_sum]
  unfold inverse
  rw [sum_over,← Nat.cast_sum]
  ring
theorem inverse_column (a b : Dart (E r)) :
    inverse r w a b - act (model r w).kernel (fun i => inverse r w i b) a +
      (∑ k, inverse r w k b) / Fintype.card (Dart (E r)) = if a = b then 1 else 0 := by
  rw [unit_col h,dimension h,kernel_row_sum,inverse]
  obtain ⟨hs,_,hq⟩ := sizes h
  obtain ⟨hn,ht⟩ := numeric h a b
  have H : (q w : ℝ) * (out r w a).card * rawM r w a b + (out r w a).card * (w.scale : ℝ) =
      q w * (((∑ k ∈ out r w a, rawM r w k b : ℕ) : ℝ)) +
      if a = b then (q w : ℝ) * (out r w a).card * w.scale else 0 := by
    exact_mod_cast ht
  have p : (w.scale : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have u : (q w : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have v : ((out r w a).card : ℝ) ≠ 0 := by exact_mod_cast (show (out r w a).card ≠ 0 by omega)
  split_ifs at H ⊢ <;> field_simp <;> linarith only [H]
theorem fundamental (hc : (model r w).Connected) :
    (model r w).fundamental (min_three h) hc = inverse r w := by
  symm
  apply (model r w).fundamental_unique (min_three h) hc (x:=fun _ => 1) (hx:=fun _ => Nat.one_pos)
  intro v a
  have ht (k : Dart (E r)) := inverse_column h a k
  have u : act (model r w).kernel (act (inverse r w) v) a =
      ∑ b, act (model r w).kernel (fun i => inverse r w i b) a * v b := by
    unfold act
    simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  change act (inverse r w) v a - act (model r w).kernel (act (inverse r w) v) a + _ = _
  rw [u]
  have e : ∑ k, act (inverse r w) v k = ∑ b, (∑ k, inverse r w k b) * v b := by
    unfold act
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  rw [e,Finset.sum_div]
  change ((∑ b, inverse r w a b * v b) - _ + _) = _
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  calc
    _ = ∑ b, (if a = b then (1 : ℝ) else 0) * v b := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← ht b]
      ring
    _ = v a := by simp
theorem coefficient (hc : (model r w).Connected) (i j : E r) :
    (r.denom : ℝ) * H ((model r w).fundamental (min_three h) hc) i j =
    entry r.h i.val j.val := by
  rw [fundamental h hc]
  have hd := (sizes h).1
  have he : (w.scale : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [checkMatrix,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  have x := (h.2 i.val (List.mem_range.mpr i.isLt)).2 j.val (List.mem_range.mpr j.isLt)
  have z := congrArg (fun n : ℕ => (n : ℝ)) x
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite (Nat.cast : ℕ → ℝ),Nat.cast_zero] at z
  simp only [H,raw,diagonal,block,Fintype.sum_bool,inverse,rawM,flat,Bool.toNat_false,
    Bool.toNat_true,Nat.add_zero,← Fin.val_inj,eq_comm (a:=j.val)]
  split_ifs at z ⊢ <;> field_simp <;> linarith only [z]
end Kemeny.Four
end MatrixProofSource
noncomputable section SmallSource
namespace Kemeny.Bounds
def allocations : List Nat → Nat → List (List Nat)
  | [], n => if n == 0 then [[]] else []
  | a :: tail, n => (List.range (n+1)).flatMap fun i =>
    (allocations tail (n-i)).map fun xs => (a+i)::xs
/-- A tuple specifies size, scaled target numerator and denominator,
    core and all labeled maximizing lengths, in the fixed normalization. -/
def maxima : List (Nat × Nat × Nat × Nat × List (List Nat)) := [
  (8,14569,60,101020312132323,[[1,1,1,1,1,1,2]]),
  (9,4128,13,101020312132333,[[1,1,1,1,1,1,3]]),
  (10,8540,19,10004121314232434,[[3,1,1,1,1,1,1,1]]),
  (11,10629,19,10004121314232434,[[4,1,1,1,1,1,1,1]]),
  (12,12908,19,10004121314232434,[[5,1,1,1,1,1,1,1]]),
  (13,10153,12,10004111423232434,[[3,1,3,1,1,2,1,1]]),
  (14,6991,7,100031113232323,[[3,1,4,1,1,2,2],[4,1,3,1,1,2,2]]),
  (15,1218,1,100031113222333,[[3,1,3,1,3,1,3]])]
/-- For the minimum the last entry lists all marked edge indices. -/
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
theorem read_eq (hi : x.length = k) (i : Fin k) :
    readAt x i.val = x[i.val]'(hi.symm ▸ i.isLt) := by
  unfold readAt
  rw [List.getElem?_eq_getElem (hi.symm ▸ i.isLt)]
  rfl
theorem list_sum (hi : x.length = k) : x.sum = ∑ i : Fin k, readAt x i.val := by
  subst k
  have h : x = List.ofFn (fun i : Fin x.length => readAt x i.val) := by
    simp only [read_eq rfl,List.ofFn_getElem]
  calc
    _ = (List.ofFn (fun i : Fin x.length => readAt x i.val)).sum := congrArg List.sum h
    _ = _ := by rw [List.ofFn_eq_map,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
theorem dot_nat (hx : x.length = k) (hy : y.length = k) :
    dot x y = ∑ i : Fin k, readAt x i.val * readAt y i.val := by
  let l := List.zipWith (· * ·) x y
  have e : l.length = k := by simp [l,hx,hy]
  rw [dot,list_sum e]
  apply Finset.sum_congr rfl
  intro i _
  rw [read_eq e,read_eq hx,read_eq hy,List.getElem_zipWith]
variable {r : Row} {w : Witness}
def valAt (r : Row) (x : List ℕ) (i : E r) : ℝ := readAt x i.val
def mulRow (r : Row) (x : List ℕ) := r.h.map fun a => dot a x
def quad (r : Row) (x : List ℕ) := dot x (mulRow r x)
def nmat (r : Row) (i j : E r) : ℝ := entry r.h i.val j.val
theorem dot_real (hx : x.length = r.b.length) (hy : y.length = r.b.length) :
    (dot x y : ℝ) = Offsets.dot (valAt r x) (valAt r y) := by
  simp [dot_nat hx hy,Offsets.dot,valAt,E]
theorem shape (h : check r = true) :
    0 < r.denom ∧ 0 < r.p.sum ∧ r.b.sum ≤ 18 ∧ r.p.length = r.b.length ∧
    r.h.length = r.b.length ∧ ∀ a ∈ r.h, a.length = r.b.length := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := h
  exact ⟨by by_contra! t; rw [Nat.eq_zero_of_le_zero t,zero_mul] at a; exact Nat.lt_irrefl _ a,
    by by_contra! t; rw [Nat.eq_zero_of_le_zero t,mul_zero] at a; exact Nat.lt_irrefl _ a,b,c,d,e⟩
theorem mul_len (h : check r = true) (x : List ℕ) : (mulRow r x).length = r.b.length := by
  simp [mulRow,(shape h).2.2.2.2.1]
theorem action_eq (h : check r = true) (hx : x.length = r.b.length) :
    valAt r (mulRow r x) = Offsets.action (nmat r) (valAt r x) := by
  funext i
  obtain ⟨_,_,_,_,hn,hw⟩ := shape h
  have ht : i.val < r.h.length := hn.symm ▸ i.isLt
  have hy := hw _ (List.getElem_mem ht)
  have he : readAt (mulRow r x) i.val = dot r.h[i.val] x := by
    rw [read_eq (mul_len h x)]
    simp [mulRow]
  unfold valAt
  rw [he,dot_nat hy hx,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [nmat,entry,List.getElem?_eq_getElem ht,readAt]
theorem quad_eq (h : check r = true) (hx : x.length = r.b.length) :
    (quad r x : ℝ) = Offsets.form (nmat r) (valAt r x) := by
  rw [quad,dot_real hx (mul_len h x),action_eq h hx,Offsets.form]
end Kemeny.Four
end RowSumsSource
noncomputable section TraceSource
/- Integral witnesses for signed active-set iterates and normalized breakpoints. -/
namespace Kemeny.Trace
open Bounds Four
structure Node where
  x : List ℤ
  c : ℤ
def get (x : List ℤ) (i : ℕ) := x[i]?.getD 0
def product (a : List ℕ) (x : List ℤ) := (List.zipWith (fun (i : ℕ) (j : ℤ) => (i : ℤ) * j) a x).sum
def coeff (r : Row) (u : Node) (i : ℕ) := product (r.h[i]?.getD []) u.x
def initOK (r : Row) (u : Node) : Bool := u.x.length == r.b.length && u.x.sum > 0
def active (r : Row) (s : List ℕ) (u : Node) : Bool :=
  initOK r u && (List.range r.b.length).all fun i =>
    if i ∈ s then get u.x i == 0 else coeff r u i == u.c
def neg (r : Row) (u : Node) := (List.range r.b.length).filter (fun i => get u.x i < 0)
def runOK (r : Row) (s : List ℕ) : List Node → Bool
  | [] => false
  | [u] => active r s u && (neg r u).isEmpty
  | u::v::t => active r s u && !(neg r u).isEmpty && runOK r (s ++ neg r u) (v::t)
structure Knot extends Node where
  t : ℕ
def enough (r : Row) (a : Knot) (i : ℕ) := get a.x i - (a.t : ℤ) * readAt r.b i
def knotOK (r : Row) (a : Knot) : Bool :=
  initOK r a.toNode && (List.range r.b.length).all fun i =>
    0 ≤ enough r a i && coeff r a.toNode i ≤ a.c
def intervalOK (r : Row) (a b : Knot) : Bool :=
  knotOK r a && knotOK r b && (a.t : ℤ)*b.x.sum < b.t*a.x.sum &&
    (List.range r.b.length).all fun i =>
      (enough r a i == 0 && enough r b i == 0) ||
      (coeff r a.toNode i == a.c && coeff r b.toNode i == b.c)
def chainOK (r : Row) (a : Knot) : List Knot → Bool
  | [] => knotOK r a && a.x.sum == (a.t : ℤ)*r.b.sum
  | b::rest => intervalOK r a b && chainOK r b rest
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
def vec (r : Row) (i : E r) := valAt r r.p i / r.p.sum
def den (r : Row) : ℝ := (r.denom : ℝ) * r.p.sum
def table (r : Row) (w : Witness) := H (inverse r w)
variable (h : check r = true) (hw : checkMatrix r w = true)
include h
omit h in
theorem mass {x : List ℕ} (hx : x.length = r.b.length) :
    ∑ i, valAt r x i = (x.sum : ℝ) := by
  rw [list_sum hx,Nat.cast_sum]
  rfl
theorem den_pos : 0 < den r := by
  unfold den
  exact mul_pos (by exact_mod_cast (shape h).1) (by exact_mod_cast (shape h).2.1)
theorem simplex : Offsets.simplex (vec r) := by
  have hp : (0 : ℝ) < r.p.sum := by exact_mod_cast (shape h).2.1
  exact ⟨fun i => div_nonneg (Nat.cast_nonneg _) hp.le,by
    unfold vec; rw [← Finset.sum_div,mass (shape h).2.2.2.1,div_self hp.ne']⟩
theorem arithmetic :
    (∀ i, valAt r (mulRow r r.p) i ≤ r.c) ∧
    Offsets.dot (valAt r (mulRow r r.p)) (valAt r r.p) = (r.c : ℝ) * r.p.sum ∧
    r.t + 2 * Offsets.dot (valAt r (mulRow r r.p)) (valAt r r.b) = 2 * (r.c : ℝ) * r.b.sum := by
  have hn := mul_len h r.p
  have hp := (shape h).2.2.2.1
  rw [← dot_real hn hp,← dot_real hn rfl]
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  have a := h.1.1.1.1.2
  change ∀ x ∈ mulRow r r.p, x ≤ r.c at a
  have b : dot (mulRow r r.p) r.p = r.c * r.p.sum := h.1.1.1.2
  have d : r.t + 2*dot (mulRow r r.p) r.b = 2*r.c*r.b.sum := h.1.1.2
  refine ⟨fun i => ?_,by exact_mod_cast b,by exact_mod_cast d⟩
  rw [valAt,read_eq hn]
  exact_mod_cast a _ (List.getElem_mem _)
include hw
variable (hc : (model r w).Connected)
include hc
omit h in
theorem scaled_entry (i j : E r) : nmat r i j = r.denom * table r w i j := by
  have ht := coefficient hw hc i j
  rw [fundamental hw hc] at ht
  exact ht.symm
omit h in
theorem row_curvature : Support.Curved (table r w) := by
  let G := model r w
  have hs := min_three hw
  have hp := (G.isFundamental hs hc _ (fun _ => Nat.one_pos)).poisson
  have t := (compatible G hs (fun _ => rfl)).curvature hp
  unfold G at t
  rw [fundamental hw hc] at t
  exact t
theorem eval_row {x : List ℕ} (hx : x.length = r.b.length) :
    valAt r (mulRow r x) = fun i => (r.denom : ℝ) *
      Offsets.action (table r w) (valAt r x) i := by
  rw [action_eq h hx]
  funext i
  simp only [Offsets.action,scaled_entry hw hc,Finset.mul_sum,mul_assoc]
theorem eval_quad {x : List ℕ} (hx : x.length = r.b.length) :
    (quad r x : ℝ) = r.denom * Offsets.form (table r w) (valAt r x) := by
  rw [quad,dot_real hx (mul_len h x),eval_row h hw hc hx]
  unfold Offsets.form Offsets.dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem action_vec (i : E r) :
    den r * Offsets.action (table r w) (vec r) i = valAt r (mulRow r r.p) i := by
  have hp : (r.p.sum : ℝ) ≠ 0 := by exact_mod_cast (shape h).2.1.ne'
  rw [eval_row h hw hc (shape h).2.2.2.1]
  simp only [Offsets.action,vec,den,← mul_div_assoc,← Finset.sum_div]
  field_simp
theorem leading_eq : den r * Offsets.form (table r w) (vec r) = r.c := by
  have hp : (r.p.sum : ℝ) ≠ 0 := by exact_mod_cast (shape h).2.1.ne'
  calc
    _ = Offsets.dot (valAt r (mulRow r r.p)) (valAt r r.p) / r.p.sum := by
      unfold Offsets.form Offsets.dot
      rw [Finset.mul_sum,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [← action_vec h hw hc i]
      change den r * ((valAt r r.p i / _) * _) = _
      ring
    _ = _ := by rw [(arithmetic h).2.1]; field_simp
theorem support_ineq (i : E r) : 0 ≤ Offsets.gap (table r w) (vec r) i := by
  have g := (arithmetic h).1 i
  rw [← action_vec h hw hc i,← leading_eq h hw hc] at g
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr ((mul_le_mul_iff_right₀ (den_pos h)).mp g))
theorem linear_eq :
    den r * Offsets.dot (Offsets.gap (table r w) (vec r)) (valAt r r.b) = r.t := by
  have e := (arithmetic h).2.2
  rw [Offsets.gap_dot,mass (r:=r) rfl]
  have t : den r * Offsets.dot (Offsets.action (table r w) (vec r)) (valAt r r.b) =
      Offsets.dot (valAt r (mulRow r r.p)) (valAt r r.b) := by
    simp only [Offsets.dot,Finset.mul_sum,← mul_assoc,action_vec h hw hc]
  have a := congrArg (fun x : ℝ => x * r.b.sum) (leading_eq h hw hc)
  have s : Offsets.dot (valAt r r.b) (Offsets.action (table r w) (vec r)) =
      Offsets.dot (Offsets.action (table r w) (vec r)) (valAt r r.b) :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [s]
  linarith only [e,t,a]
theorem optimizer (x : E r → ℝ) (hx : Offsets.simplex x) :
    ∑ i, (x i - vec r i)^2 ≤ 3 * (Offsets.form (table r w) (vec r) -
    Offsets.form (table r w) x) :=
  Support.certificate (symmetric _) (row_curvature hw hc) (simplex h)
    (support_ineq h hw hc) x hx
theorem bounded {x : E r → ℝ} {m : ℕ} (hs : ∑ i, x i = m)
    (hx : ∀ i, valAt r r.b i ≤ x i) :
    den r * Offsets.form (table r w) x ≤ m^2 * (r.c : ℝ) - m * (r.t : ℝ) := by
  have h1 : ∑ i, (x i - (m : ℝ) * vec r i) = 0 := by
    rw [Finset.sum_sub_distrib,hs,← Finset.mul_sum,(simplex h).2,mul_one,sub_self]
  have ht := row_curvature hw hc _ h1
  have h0 : 0 ≤ ∑ i, (x i - (m : ℝ) * vec r i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have u : Offsets.dot (Offsets.gap (table r w) (vec r)) (valAt r r.b) ≤
      Offsets.dot (Offsets.gap (table r w) (vec r)) x :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hx i) (support_ineq h hw hc i))
  have hh := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg m)
  have le : Offsets.form (table r w) x ≤
      (m : ℝ)^2 * Offsets.form (table r w) (vec r) -
      m * Offsets.dot (Offsets.gap (table r w) (vec r)) (valAt r r.b) := by
    rw [Offsets.form_centered (H:=table r w) (symmetric _) (vec r) x _ hs]
    linarith
  apply (mul_le_mul_of_nonneg_left le (den_pos h).le).trans_eq
  rw [mul_sub,mul_left_comm (den r),leading_eq h hw hc,mul_left_comm (den r),linear_eq h hw hc]
theorem discrete_bound {x : List ℕ} {m : ℕ} (hn : x.length = r.b.length)
    (hs : x.sum = m) (hx : ∀ i, valAt r r.b i ≤ valAt r x i) :
    r.p.sum * quad r x + m*r.t ≤ m*m*r.c := by
  have hu := bounded h hw hc (m:=m) ((mass hn).trans (by rw [hs])) hx
  have he := eval_quad h hw hc hn
  have q : (r.p.sum : ℝ) * quad r x + (m : ℝ)*r.t ≤ (m : ℝ)*m*r.c := by
    rw [he]
    unfold den at hu
    linarith
  exact_mod_cast q
end Kemeny.Four
end RowSupportSource
noncomputable section TraceAuxSource
namespace Kemeny.Trace
open Four Bounds
variable {r : Row} {w : Witness} {u : Node} {k : ℕ}
theorem scale_sum {x : List ℤ} (hi : x.length = k) : x.sum = ∑ i : Fin k, get x i.val := by
  subst k
  have h : x = List.ofFn (fun i : Fin x.length => get x i.val) := by
    conv => lhs; rw [← List.ofFn_get x]
    exact congrArg List.ofFn (funext fun i => by simp [get])
  calc
    _ = (List.ofFn (fun i : Fin x.length => get x i.val)).sum := congrArg List.sum h
    _ = _ := by rw [List.ofFn_eq_map,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
theorem dot_eq {a : List ℕ} {x : List ℤ} (ha : a.length = k) (hx : x.length = k) :
    product a x = ∑ i : Fin k, (readAt a i.val : ℤ) * get x i.val := by
  let l := List.zipWith (fun (i : ℕ) (j : ℤ) => (i : ℤ) * j) a x
  have e : l.length = k := by simp [l,ha,hx]
  rw [product,scale_sum e]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val < k := i.isLt
  unfold get
  rw [List.getElem?_eq_getElem (e.symm ▸ hi),List.getElem?_eq_getElem (hx.symm ▸ hi),
    read_eq ha]
  simp [l]
def xval (r : Row) (u : Node) (i : E r) : ℝ := get u.x i.val / (u.x.sum : ℝ)
def lambda (r : Row) (u : Node) : ℝ := u.c / ((r.denom : ℝ)*u.x.sum)
def time (a : Knot) : ℝ := a.t / (a.x.sum : ℝ)
theorem ok (h : initOK r u = true) : u.x.length = r.b.length ∧ 0 < (u.x.sum : ℝ) := by
  simp only [initOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  exact ⟨h.1,by exact_mod_cast h.2⟩
theorem normalized (h : initOK r u = true) : ∑ i, xval r u i = 1 := by
  have ht : ∑ i : E r, get u.x i.val = u.x.sum := (scale_sum (ok h).1).symm
  simp only [xval,← Finset.sum_div,← Int.cast_sum,ht,div_self (ok h).2.ne']
variable (h : check r = true) (hw : checkMatrix r w = true) (hc : (model r w).Connected)
  (hu : initOK r u = true)
include h hu in
theorem positive : 0 < (r.denom : ℝ)*u.x.sum :=
  mul_pos (by exact_mod_cast (shape h).1) (ok hu).2
include h hw hc hu in
theorem gradient (i : E r) :
    ((r.denom : ℝ) * u.x.sum) * Offsets.action (table r w) (xval r u) i = coeff r u i.val := by
  have hi : i.val < r.h.length := (shape h).2.2.2.2.1.symm ▸ i.isLt
  have a := (shape h).2.2.2.2.2 _ (List.getElem_mem hi)
  rw [coeff,List.getElem?_eq_getElem hi,Option.getD_some,dot_eq a (ok hu).1,Int.cast_sum,
    Offsets.action,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have eq := scaled_entry hw hc i j
  change ((readAt (r.h[i.val]?.getD []) j.val : ℕ) : ℝ) = _ at eq
  rw [List.getElem?_eq_getElem hi,Option.getD_some] at eq
  rw [Int.cast_mul,Int.cast_natCast,eq,xval]
  have := (ok hu).2
  field_simp
include h hw hc hu in
theorem equal (i : E r) (he : coeff r u i.val = u.c) :
    Offsets.action (table r w) (xval r u) i = lambda r u := by
  rw [lambda,eq_div_iff (positive h hu).ne',mul_comm,gradient h hw hc hu,he]
end Kemeny.Trace
end TraceAuxSource
noncomputable section RowConnectedSource
namespace Kemeny.Four
open Bounds Doubling FirstHit DartGraph
variable {r : Row} {w : Witness}
theorem invariant (hw : checkMatrix r w = true) (f : Dart (E r) → ℝ)
    (hi : ∀ i j, (model r w).kernel i j ≠ 0 → f i = f j) (b : Dart (E r)) :
    f b = ∑ a, f a * (1 / Fintype.card (Dart (E r)) : ℝ) := by
  let G := model r w
  have pe : ∑ a, f a * act G.kernel (fun i => inverse r w i b) a =
      ∑ a, f a * inverse r w a b := by
    simp only [act,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = ∑ i, G.kernel i j * (f j * inverse r w j b) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : G.kernel i j = 0
        · simp [h]
        rw [hi _ _ h]
        ring
      _ = _ := by rw [← Finset.sum_mul,G.kernel_col (min_three hw),one_mul]
  have t (a : Dart (E r)) := congrArg (f a * ·) (inverse_column hw a b)
  have e := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => t i)
  simp only [mul_add,mul_sub,mul_ite,mul_one,mul_zero,unit_col hw,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] at e
  unfold G at pe
  rw [pe,sub_self,zero_add] at e
  exact e.symm
theorem connected (hw : checkMatrix r w = true) : (model r w).Connected := by
  classical
  let G := model r w
  intro a b
  let R := fun v u => ∃ k, G.tail k = v ∧ G.tail (G.rev k) = u
  let reach := fun i => Relation.ReflTransGen R (G.tail a) (G.tail i)
  let f := fun i => if reach i then (1:ℝ) else 0
  have hi (i j) (h : G.kernel i j ≠ 0) : f i = f j := by
    have e : G.tail j = G.tail (G.rev i) := by
      unfold kernel at h
      split at h
      · rename_i hh
        exact (Finset.mem_filter.mp (Finset.mem_erase.mp hh).2).2
      exact (h rfl).elim
    have x : reach i ↔ reach j :=
      ⟨fun ht => ht.tail ⟨i,rfl,e.symm⟩,
       fun ht => ht.tail ⟨G.rev i,e.symm,congrArg G.tail (G.invol i)⟩⟩
    simp only [f,x]
  have same := (invariant hw f hi a).trans (invariant hw f hi b).symm
  have h0 : reach a := .refl
  by_contra hn
  have h1 : ¬reach b := hn
  simp [f,h0,h1] at same
end Kemeny.Four
end RowConnectedSource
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
noncomputable section OrbitSource
/- Relabelling of parallel edges and coincidences among affine families. -/
namespace Kemeny.Orbit
section Parallel
variable {E C : Type*} (cls : E → C) (loop : C → Prop)
  (rep : C → E) (hrep : ∀ c, cls (rep c) = c)
  (l : E → ℕ)
/-- Classes include loops. The parallel restriction only matters on nonloops. -/
def legal : Prop :=
  (∀ e, 1 ≤ l e) ∧ (∀ e, loop (cls e) → 3 ≤ l e) ∧
  (∀ i j, cls i = cls j → l i = 1 → l j = 1 → i = j)
def normalized : Prop :=
  (∀ e, 1 ≤ l e) ∧ (∀ e, loop (cls e) → 3 ≤ l e) ∧
  (∀ e, e ≠ rep (cls e) → 2 ≤ l e)
theorem normalized_legal (h : normalized cls loop rep l) : legal cls loop l := by
  refine ⟨h.1, h.2.1, ?_⟩
  have hp (i) (hi : l i = 1) : i = rep (cls i) := by
    by_contra hn
    have := h.2.2 i hn
    omega
  intro i j he hi hj
  exact (hp i hi).trans ((congrArg rep he).trans (hp j hj).symm)
include hrep in
theorem normalize (h : legal cls loop l) :
    ∃ σ : E ≃ E, (∀ i, cls (σ i) = cls i) ∧ normalized cls loop rep (l ∘ σ) := by
  classical
  have hex (c : C) : ∃ a, cls a = c ∧ ∀ i, cls i = c → l i = 1 → a = i := by
    by_cases hx : ∃ e, cls e = c ∧ l e = 1
    · obtain ⟨e,he,hl⟩ := hx
      exact ⟨e, he, fun i hi ht => h.2.2 e i (he.trans hi.symm) hl ht⟩
    · exact ⟨rep c, hrep c, fun i hi ht => (hx ⟨i,hi,ht⟩).elim⟩
  choose a ha hu using hex
  let s := fun i => Equiv.swap (rep (cls i)) (a (cls i)) i
  have hc (i) : cls (s i) = cls i := by
    by_cases hr : i = rep (cls i)
    · unfold s
      conv => lhs; arg 1; arg 2; rw [hr]
      rw [Equiv.swap_apply_left, ha]
    by_cases hx : i = a (cls i)
    · unfold s
      conv => lhs; arg 1; arg 2; rw [hx]
      rw [Equiv.swap_apply_right, hrep]
    exact congrArg cls (Equiv.swap_apply_of_ne_of_ne hr hx)
  have hinv : Function.Involutive s := by
    intro i
    change Equiv.swap (rep (cls (s i))) (a (cls (s i))) (s i) = i
    rw [hc]
    unfold s
    simp
  refine ⟨⟨s,s,hinv,hinv⟩,hc,fun i => h.1 (s i),
    fun i hl => h.2.1 (s i) (by rwa [hc]), ?_⟩
  intro i hi
  change 2 ≤ l (s i)
  by_contra hlt
  have hpos := h.1 (s i)
  have hh := hu (cls i) (s i) (hc i) (by omega)
  have hs := hinv i
  change Equiv.swap (rep (cls (s i))) (a (cls (s i))) (s i) = i at hs
  rw [hc, ← hh, Equiv.swap_apply_right] at hs
  exact hi hs.symm
theorem legal_iff (hrep' : ∀ c, cls (rep c) = c) :
    legal cls loop l ↔ ∃ σ : E ≃ E, (∀ i, cls (σ i) = cls i) ∧
      normalized cls loop rep (l ∘ σ) := by
  refine ⟨normalize cls loop rep hrep' l, ?_⟩
  rintro ⟨σ,hσ,h⟩
  have ht := normalized_legal cls loop rep _ h
  have hc (i) : cls (σ.symm i) = cls i := by simpa using (hσ (σ.symm i)).symm
  refine ⟨fun i => by simpa using ht.1 (σ.symm i), ?_, ?_⟩
  · intro i hi
    simpa using ht.2.1 (σ.symm i) (by rwa [hc])
  intro i j he hi hj
  apply σ.symm.injective
  exact ht.2.2 _ _ (by rw [hc, hc, he]) (by simpa using hi) (by simpa using hj)
end Parallel
theorem coordinate (a b u v : ℤ) (k : ℕ) (hk : (a - b).natAbs < k) :
    a + k * u = b + k * v ↔ a = b ∧ u = v := by
  refine ⟨fun h => ?_, by rintro ⟨rfl,rfl⟩; rfl⟩
  have hm : a - b = (k : ℤ) * (v - u) := by linarith only [h]
  have he : u = v := by
    by_contra hn
    rw [hm, Int.natAbs_mul, Int.natAbs_natCast] at hk
    have hp : 0 < (v-u).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn))
    exact (Nat.not_lt_of_le (Nat.le_mul_of_pos_right k hp)) hk
  rw [he] at h
  exact ⟨add_right_cancel h, he⟩
/-- Relabellings may include permutations exchanging a designated short
representative with another member of the same parallel class. -/
theorem stable {E F : Type*} [Fintype E] [Fintype F]
    (S : Set (E ≃ F)) (a u : E → ℤ) (b v : F → ℤ)
    (k : ℕ) (hk : (Finset.univ : Finset (E × F)).sup
      (fun p => (a p.1 - b p.2).natAbs) < k) :
    (∃ σ ∈ S, ∀ i, a i + k * u i = b (σ i) + k * v (σ i)) ↔
    (∃ σ ∈ S, ∀ i, a i = b (σ i) ∧ u i = v (σ i)) := by
  have h (i j) := coordinate (a i) (b j) (u i) (v j) k
    (lt_of_le_of_lt (Finset.le_sup (f := fun p : E × F => (a p.1 - b p.2).natAbs)
      (Finset.mem_univ (i,j))) hk)
  simp only [h]
end Kemeny.Orbit
end OrbitSource
noncomputable section ProfileSource
namespace Kemeny.Profile
open Strand CoreCode GraphK Doubling Offsets
variable {I V : Type} [DecidableEq V] (f : Dart I → V)
def endsOf (i : I) : Finset V := {f (i,false), f (i,true)}
abbrev ClassOf := Set.range (endsOf f)
def cls (i : I) : ClassOf f := ⟨_,i,rfl⟩
def loopClass (c : ClassOf f) := c.val.card = 1
instance loopDec : DecidablePred (loopClass f) := fun c =>
  inferInstanceAs (Decidable (c.val.card = 1))
def rep (c : ClassOf f) : I := c.prop.choose
theorem rep_spec (c : ClassOf f) : cls f (rep f c) = c :=
  Subtype.ext c.prop.choose_spec
theorem loop_iff (i : I) : loopClass f (cls f i) ↔ f (i,false) = f (i,true) := by
  change ({f (i,false),f (i,true)} : Finset V).card = 1 ↔ _
  by_cases h : f (i,false) = f (i,true)
  · simp [h]
  simp [Finset.card_pair h,h]
theorem same_class {i j : I} (h : cls f i = cls f j) :
    (f (i,false) = f (j,false) ∧ f (i,true) = f (j,true)) ∨
    (f (i,false) = f (j,true) ∧ f (i,true) = f (j,false)) := by
  have e : endsOf f i = endsOf f j := congrArg Subtype.val h
  have a : f (i,false) ∈ endsOf f j := by rw [← e]; simp [endsOf]
  have b : f (i,true) ∈ endsOf f j := by rw [← e]; simp [endsOf]
  have c : f (j,false) ∈ endsOf f i := by rw [e]; simp [endsOf]
  have d : f (j,true) ∈ endsOf f i := by rw [e]; simp [endsOf]
  simp [endsOf] at a b c d
  grind
theorem orient {i j : Dart I} (h : f i = f j) (k : f (i.1,!i.2) = f (j.1,!j.2)) :
    cls f i.1 = cls f j.1 := by
  have u (d : Dart I) : endsOf f d.1 = {f d, f (d.1,!d.2)} := by
    rcases d with ⟨a,b⟩
    cases b
    · rfl
    exact Finset.pair_comm _ _
  apply Subtype.ext
  change endsOf f i.1 = endsOf f j.1
  rw [u i,u j,h,k]
theorem legal (l : I → ℤ) (hp : ∀ i, 0 < l i) :
    Legal (pairedCore f) (dep l) ↔ Orbit.legal (cls f) (loopClass f) (fun i => (l i).toNat) := by
  simp only [Orbit.legal]
  constructor
  · intro h
    refine ⟨fun i => by have := hp i; omega,?_,?_⟩
    · intro i hi
      have hu := h.1 (i,false) ((loop_iff f i).mp hi)
      change 2 ≤ (l i).toNat - 1 at hu
      omega
    intro i j a b c
    have x : dep l (i,false) = 0 := by simp [dep,b]
    rcases same_class f a with ⟨u,v⟩|⟨u,v⟩
    · exact congrArg Prod.fst (h.2 (i,false) (j,false) u v x (by simp [dep,c]))
    · exact congrArg Prod.fst (h.2 (i,false) (j,true) u v x (by simp [dep,c]))
  intro h
  have hl (i : I) (e : f (i,false) = f (i,true)) : 3 ≤ (l i).toNat :=
    h.2.1 i ((loop_iff f i).mpr e)
  constructor
  · rintro ⟨i,b⟩ e
    have he : f (i,false) = f (i,true) := by cases b; exact e; exact e.symm
    change 2 ≤ (l i).toNat - 1
    have := hl i he
    omega
  intro i j a b c d
  have x := h.1 i.1
  have y := h.1 j.1
  unfold dep at c d
  have e := h.2.2 i.1 j.1 (orient f a b) (by omega) (by omega)
  rcases i with ⟨p,u⟩
  rcases j with ⟨q,v⟩
  cases show p = q from e
  change f (p,u) = f (p,v) at a
  change (l p).toNat - 1 = 0 at c
  cases u <;> cases v
  · rfl
  · have := hl p a; omega
  · have := hl p a.symm; omega
  · rfl
theorem permutes (σ : I ≃ I) (h : ∀ i, cls f (σ i) = cls f i) :
    ∃ φ : Iso (pairedCore f) (pairedCore f), ∀ d, (φ.toDart d).1 = σ d.1 := by
  have local_perm (i : I) : ∃ e : Bool ≃ Bool, (∀ b, e (!b) = !(e b)) ∧
      ∀ b, f (σ i,e b) = f (i,b) := by
    rcases same_class f (h i) with ⟨x,y⟩|⟨x,y⟩
    · exact ⟨Equiv.refl _,fun _ => rfl,by intro b; cases b; exact x; exact y⟩
    exact ⟨⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩,fun _ => rfl,
      by intro b; cases b; exact y; exact x⟩
  choose e he ht using local_perm
  let τ := (Equiv.prodCongrRight e).trans (Equiv.prodCongr σ (Equiv.refl _))
  have hh (d : Dart I) : f (τ d) = f d := ht _ _
  refine ⟨⟨τ,?_,?_⟩,fun _ => rfl⟩
  · intro d
    exact Prod.ext rfl (he _ _)
  intro d i
  change f d = f i ↔ f (τ d) = f (τ i)
  rw [hh,hh]
variable [DecidableEq I]
def lower (i : I) : ℤ :=
  if loopClass f (cls f i) then 3 else if i = rep f (cls f i) then 1 else 2
theorem between (i : I) : 0 < lower f i ∧ lower f i ≤ 3 := by
  unfold lower
  split_ifs <;> decide
theorem lower_iff (l : I → ℤ) :
    (∀ i, lower f i ≤ l i) ↔
    Orbit.normalized (cls f) (loopClass f) (rep f) (fun i => (l i).toNat) := by
  simp only [Orbit.normalized]
  constructor
  · intro h
    refine ⟨fun i => by have := h i; have := (between f i).1; omega,?_,?_⟩
    · intro i hi
      have hu := h i
      rw [lower,ite_eq_left hi] at hu
      omega
    intro i hi
    have hu := h i
    unfold lower at hu
    split at hu
    · omega
    omega
  intro h i
  unfold lower
  split
  next hl => have := h.2.1 i hl; omega
  split
  · have := h.1 i; omega
  next hi => have := h.2.2 i hi; omega
theorem legal_of_lower (l : I → ℤ) (h : ∀ i, lower f i ≤ l i) :
    Legal (pairedCore f) (dep l) :=
  (legal f l (fun i => lt_of_lt_of_le (between f i).1 (h i))).mpr
    (Orbit.normalized_legal _ _ _ _ ((lower_iff f l).mp h))
variable {r : ℕ} (c : Code r)
abbrev bound := lower c.val.2
theorem positive (i : Ed c) : 0 < bound c i := (between _ _).1
variable {D W : Type} [Fintype D] [DecidableEq W] {G : DartGraph D W} {hd : MinTwo G}
theorem normalizedIso (ψ : Iso (gr c) (core hd)) (hs : Simple G) :
    ∃ φ : Iso (gr c) (core hd), ∀ i, bound c i ≤ lengths φ i := by
  have h := (legal c.val.2 (lengths ψ) (length_pos ψ)).mp (original_legal ψ (rev c) hs)
  obtain ⟨σ,u,v⟩ := Orbit.normalize _ _ (rep c.val.2) (rep_spec _) _ h
  obtain ⟨ρ,w⟩ := permutes c.val.2 σ u
  let φ : Iso (gr c) (core hd) := join ρ ψ
  have he (i : Ed c) : (lengths φ i).toNat = (lengths ψ (σ i)).toNat := by
    have t := dart_length ψ (rev c) (ρ.toDart (i,false))
    rw [w] at t
    exact (dart_length φ (rev c) (i,false)).trans t.symm
  refine ⟨φ,(lower_iff c.val.2 (lengths φ)).mpr ?_⟩
  exact (show (fun i => (lengths φ i).toNat) =
    (fun i => (lengths ψ i).toNat) ∘ σ from funext he).symm ▸ v
theorem complete [Fintype W] {m : ℕ} (hr : 2 ≤ r) (hm : Fintype.card D = 2*m)
    (hn : m + 1 = Fintype.card W + r) (hd : MinTwo G) (hc : G.Connected) (hs : Simple G) :
    ∃ c : Code r, ∃ φ : Iso (gr c) (core hd), admissible (bound c) m (lengths φ) := by
  obtain ⟨c,⟨ψ⟩⟩ := covers hr hm hn hd hc
  obtain ⟨φ,h⟩ := normalizedIso c ψ hs
  exact ⟨c,φ,length_sum φ (rev c) hc (Classical.arbitrary _) hm,h⟩
end Kemeny.Profile
end ProfileSource
noncomputable section RowBoundsSource
namespace Kemeny.RowBounds
open Four Bounds Profile Strand CoreCode Doubling
variable {r : Row} {w : Witness}
def B (r : Row) (i : E r) : ℤ := readAt r.b i.val
def earlier (r : Row) (w : Witness) (i : E r) :=
  (List.range i.val).any fun j => readAt w.tails (2*j) == readAt w.tails (2*i.val) &&
    readAt w.tails (2*j+1) == readAt w.tails (2*i.val+1)
abbrev tail (r : Row) (w : Witness) := (model r w).tail
theorem spec (hw : checkMatrix r w = true) (i : E r) :
    tail r w (i,false) ≤ tail r w (i,true) ∧
    B r i = if tail r w (i,false) = tail r w (i,true) then 3
      else if earlier r w i then 2 else 1 := by
  simp only [checkMatrix,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at hw
  obtain ⟨⟨a,b⟩,_⟩ := hw.2 _ (List.mem_range.mpr i.isLt)
  refine ⟨a,?_⟩
  change ((r.b[i.val]?.getD 0 : ℕ) : ℤ) =
    if readAt w.tails (2*i.val) = readAt w.tails (2*i.val+1) then 3
    else if earlier r w i then 2 else 1
  rw [b]
  simp [readAt,earlier,apply_ite (Nat.cast : ℕ → ℤ)]
theorem pos (hw : checkMatrix r w = true) (i : E r) : 0 < B r i := by
  rw [(spec hw i).2]
  split_ifs <;> decide
def members (r : Row) (w : Witness) (a : ClassOf (tail r w)) :=
  Finset.univ.filter fun i => cls (tail r w) i = a
theorem inhabited (a : ClassOf (tail r w)) : (members r w a).Nonempty :=
  ⟨rep _ a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rep_spec _ _⟩⟩
def first (r : Row) (w : Witness) (a : ClassOf (tail r w)) :=
  (members r w a).min' (inhabited a)
theorem first_spec (a : ClassOf (tail r w)) : cls (tail r w) (first r w a) = a :=
  (Finset.mem_filter.mp (show first r w a ∈ members r w a from Finset.min'_mem _ _)).2
theorem prior (hw : checkMatrix r w = true) (i : E r) :
    earlier r w i = true ↔ i ≠ first r w (cls (tail r w) i) := by
  let a := cls (tail r w) i
  have e (j) (hj : cls (tail r w) j = a) : first r w a ≤ j :=
    Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  simp only [earlier,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨j,hj,h,k⟩ he
    let u : E r := ⟨j,hj.trans i.isLt⟩
    have h' : cls (tail r w) u = a := orient (tail r w) (i:=(u,false)) (j:=(i,false)) h k
    have hi : i ≤ u := he.symm ▸ e u h'
    exact (not_le.mpr hj) hi
  intro ne
  let j := first r w a
  have lt : j < i := lt_of_le_of_ne (e i rfl) (Ne.symm ne)
  obtain ⟨h,k⟩|⟨h,k⟩ := same_class (tail r w) (first_spec a)
  · exact ⟨j.val,lt,h,k⟩
  have s := (spec hw j).1
  have t := (spec hw i).1
  change tail r w (j,false) = tail r w (i,true) at h
  change tail r w (j,true) = tail r w (i,false) at k
  refine ⟨j.val,lt,?_,?_⟩
  · change tail r w (j,false) = tail r w (i,false)
    omega
  · change tail r w (j,true) = tail r w (i,true)
    omega
theorem lower (hw : checkMatrix r w = true) (l : E r → ℤ) :
    (∀ i, B r i ≤ l i) ↔ Orbit.normalized (cls (tail r w)) (loopClass (tail r w))
      (first r w) (fun i => (l i).toNat) ∧ (∀ i, 0 < l i) := by
  simp only [Orbit.normalized]
  constructor
  · intro h
    have p (i) := (pos hw i).trans_le (h i)
    refine ⟨⟨fun i => by have := p i;omega,?_,?_⟩,p⟩
    · intro i hi
      have t := h i
      rw [(spec hw i).2,ite_eq_left ((loop_iff _ _).mp hi)] at t
      omega
    · intro i hi
      have t := h i
      rw [(spec hw i).2,ite_eq_left ((prior hw i).mpr hi)] at t
      split at t <;> omega
  rintro ⟨⟨_,h,k⟩,p⟩ i
  rw [(spec hw i).2]
  split
  next he => have := h i ((loop_iff _ _).mpr he);omega
  split
  next he => have := k i ((prior hw i).mp he);omega
  exact p i
end Kemeny.RowBounds
end RowBoundsSource
noncomputable section SmallProofSource
namespace Kemeny.Four
open Bounds
def covers (b x : List ℕ) :=
  x.length = b.length ∧ ∀ i < b.length, readAt b i ≤ readAt x i
theorem covers_cons (a t : ℕ) (b x : List ℕ) :
    covers (a::b) (t::x) ↔ a ≤ t ∧ covers b x := by
  simp only [covers,List.length_cons,Nat.succ.injEq]
  constructor
  · rintro ⟨e,f⟩
    exact ⟨f 0 (Nat.succ_pos _),e,fun i hi => f (i+1) (Nat.succ_lt_succ hi)⟩
  rintro ⟨h,e,k⟩
  refine ⟨e,?_⟩
  rintro (_|i) hi
  · exact h
  exact k i (Nat.lt_of_succ_lt_succ hi)
theorem alloc_mem (b x : List ℕ) (n : ℕ) :
    x ∈ allocations b n ↔ covers b x ∧ x.sum = b.sum+n := by
  induction b generalizing x n with
  | nil =>
    cases x <;> by_cases e : n = 0 <;> simp [allocations,e,covers]
    omega
  | cons a b ih =>
    cases x with
    | nil => simp [allocations,covers]
    | cons t x =>
      simp only [allocations,List.mem_flatMap,List.mem_range,List.mem_map,
        List.cons.injEq,covers_cons,List.sum_cons]
      constructor
      · rintro ⟨i,hi,y,hy,rfl,rfl⟩
        obtain ⟨h,k⟩ := (ih y _).mp hy
        exact ⟨⟨Nat.le_add_right _ _,h⟩,by omega⟩
      rintro ⟨⟨h,hx⟩,u⟩
      have w : b.sum ≤ x.sum := by
        rw [list_sum (rfl : b.length = b.length),list_sum hx.1]
        exact Finset.sum_le_sum (fun i _ => hx.2 _ i.isLt)
      exact ⟨t-a,by omega,x,(ih _ _).mpr ⟨hx,by omega⟩,by omega,rfl⟩
variable {r : Row} {w : Witness} {x : List ℕ}
theorem above (h : covers r.b x) (i : E r) : valAt r r.b i ≤ valAt r x i := by
  unfold valAt
  exact_mod_cast h.2 _ i.isLt
theorem cost_comm (u v : List ℕ) : dot u v = dot v u := by
  induction u generalizing v with
  | nil => simp [dot]
  | cons a u ih =>
    cases v with
    | nil => simp [dot]
    | cons b v =>
      change a*b + dot u v = b*a + dot v u
      rw [mul_comm,ih]
theorem quad_def (r : Row) (x : List ℕ) : dot x (r.h.map (dot x)) = quad r x := by
  have he : dot x = fun u => dot u x := funext (cost_comm x)
  exact congrArg (dot x) (congrArg (fun f => r.h.map f) he)
theorem short_max (h : check r = true) (hw : checkMatrix r w = true)
    (hc : (model r w).Connected) (ht : shortMax r = true)
    {m num den tag : ℕ} {xs : List (List ℕ)} (e : (m,num,den,tag,xs) ∈ maxima)
    (hx : covers r.b x) (hm : x.sum = m) :
    den * quad r x ≤ num * r.denom ∧
      (den * quad r x = num * r.denom ↔ tag = r.tag ∧ x ∈ xs) := by
  have hu := List.all_eq_true.mp ht (m,num,den,tag,xs) e
  dsimp only at hu
  have hs : r.b.sum ≤ m := by
    rw [← hm,list_sum (rfl : r.b.length = r.b.length),list_sum hx.1]
    exact Finset.sum_le_sum (fun i _ => hx.2 _ i.isLt)
  split at hu
  next hb =>
    simp only [Bool.or_eq_true,decide_eq_true_eq] at hb
    have hb' := hb.resolve_left (not_lt_of_ge hs)
    have hh := Nat.mul_le_mul_right den (discrete_bound h hw hc hx.1 hm (above hx))
    have hl : den * quad r x < num * r.denom := by
      by_contra! nt
      have v := Nat.mul_le_mul_right r.p.sum nt
      linarith
    have hn := bne_iff_ne.mp hu
    exact ⟨hl.le,iff_of_false hl.ne (fun t => hn t.1)⟩
  have ha : x ∈ allocations r.b (m-r.b.sum) := (alloc_mem _ _ _).mpr ⟨hx,by omega⟩
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq,quad_def] at hu
  refine ⟨hu.1 _ ha,?_⟩
  have eq := congrArg (fun ys => x ∈ ys) hu.2
  by_cases k : tag = r.tag <;> simpa [ha,k] using iff_of_eq eq
end Kemeny.Four
end SmallProofSource
noncomputable section RowListSource
namespace Kemeny.RowList
open Bounds Four RowBounds Offsets
variable {r : Row} {w : Witness} {m : ℕ} {l : E r → ℤ}
def pack (r : Row) (l : E r → ℤ) : List ℕ := List.ofFn fun i => (l i).toNat
def unpack (r : Row) (x : List ℕ) (i : E r) : ℤ := readAt x i.val
theorem len (l : E r → ℤ) : (pack r l).length = r.b.length := List.length_ofFn
theorem coord (l : E r → ℤ) (i : E r) : readAt (pack r l) i.val = (l i).toNat := by
  simp [pack,readAt,i.isLt]
theorem total (x : List ℕ) (hx : x.length = r.b.length) :
    ∑ i, unpack r x i = (x.sum : ℤ) := by
  rw [list_sum hx,Nat.cast_sum]
  rfl
theorem recover {x : List ℕ} (h : x.length = r.b.length) : pack r (unpack r x) = x := by
  apply List.ext_getElem ((len _).trans h.symm)
  intro i hi hj
  let e : E r := ⟨i,by omega⟩
  have he := coord (unpack r x) e
  change readAt _ i = (readAt x i : ℤ).toNat at he
  simpa only [readAt,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.getD_some,Int.toNat_natCast] using he
theorem pack_inv (hw : checkMatrix r w = true) (h : admissible (B r) m l) :
    unpack r (pack r l) = l := by
  funext i
  rw [unpack,coord,Int.toNat_of_nonneg ((pos hw i).trans_le (h.2 i)).le]
theorem legal_iff (x : List ℕ) (hx : x.length = r.b.length) :
    admissible (B r) m (unpack r x) ↔ covers r.b x ∧ x.sum = m := by
  unfold admissible
  rw [total _ hx]
  constructor
  · rintro ⟨he,h⟩
    refine ⟨⟨hx,fun i hi => ?_⟩,by exact_mod_cast he⟩
    have a := h ⟨i,hi⟩
    simp only [B,unpack,Int.ofNat_le] at a
    exact a
  rintro ⟨h,he⟩
  exact ⟨by rw [he],fun i => Int.ofNat_le.mpr (h.2 i i.isLt)⟩
theorem feasible (hw : checkMatrix r w = true) (h : admissible (B r) m l) :
    covers r.b (pack r l) ∧ (pack r l).sum = m := by
  rw [← legal_iff _ (len l),pack_inv hw h]
  exact h
theorem lift (x : List ℕ) : liftInt (unpack r x) = valAt r x := by
  funext i
  simp [liftInt,unpack,valAt]
theorem scaled (h : check r = true) (hw : checkMatrix r w = true)
    (hl : admissible (B r) m l) :
    (r.denom : ℝ)*form (table r w) (liftInt l) = quad r (pack r l) := by
  have e := eval_quad h hw (Four.connected hw) (len l)
  rw [← lift,pack_inv hw hl] at e
  exact e.symm
end Kemeny.RowList
end RowListSource
noncomputable section FaceTheorySource
namespace Kemeny.Face
open Bounds Four Offsets Doubling
variable {r : Row} {u : Witness} {q : List ℤ} {L : ℤ} {M : List (List ℕ)}
def shift (r : Row) (q : List ℤ) (i : E r) : ℝ := (Trace.get q i.val : ℝ)/12
def image (r : Row) (q : List ℤ) := r.h.map (fun a => idot (a.map Int.ofNat) q)
def cost (r : Row) (u : Witness) (q : List ℤ) (i : E r) :=
  -(r.t : ℝ)/den r - 2 * action (table r u) (shift r q) i
def drift (r : Row) (u : Witness) (q : List ℤ) (m : ℝ) (i : E r) :=
  m * gap (table r u) (vec r) i + cost r u q i
def residual (r : Row) (q : List ℤ) (m : ℝ) (x : E r → ℝ) (i : E r) :=
  x i - m * vec r i - shift r q i
theorem signed {x y : List ℤ} {k : ℕ} (hx : x.length = k) (hy : y.length = k) :
    idot x y = ∑ i : Fin k, Trace.get x i.val * Trace.get y i.val := by
  let l := List.zipWith (· * ·) x y
  have e : l.length = k := by simp [l,hx,hy]
  rw [idot,Trace.scale_sum e]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val < k := i.isLt
  unfold Trace.get
  rw [List.getElem?_eq_getElem (e.symm ▸ hi),List.getElem?_eq_getElem (hx.symm ▸ hi),
    List.getElem?_eq_getElem (hy.symm ▸ hi)]
  simp [l]
variable (h : check r = true) (hw : checkMatrix r u = true) (hf : face r q L M = true)
include hf in
theorem data : q.length = r.b.length ∧ q.sum = 0 ∧ idot (image r q) q + 12*r.denom*L = 0 := by
  simp only [face,Bool.and_eq_true,beq_iff_eq] at hf
  exact ⟨hf.1.1.1.1,hf.1.1.1.2,hf.1.1.2⟩
include h hw hf
theorem action_shift (i : E r) :
    12 * (r.denom : ℝ) * action (table r u) (shift r q) i = Trace.get (image r q) i.val := by
  have hi : i.val < r.h.length := (shape h).2.2.2.2.1.symm ▸ i.isLt
  have a := (shape h).2.2.2.2.2 _ (List.getElem_mem hi)
  rw [image,Trace.get,List.getElem?_map,List.getElem?_eq_getElem hi]
  simp only [Option.map_some,Option.getD_some]
  rw [signed (by rw [List.length_map,a]) (data hf).1,Int.cast_sum,action,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have eq := scaled_entry hw (Four.connected hw) i j
  change ((readAt (r.h[i.val]?.getD []) j.val : ℕ) : ℝ) = _ at eq
  rw [List.getElem?_eq_getElem hi,Option.getD_some] at eq
  rw [Int.cast_mul,Trace.get,List.getElem?_map,List.getElem?_eq_getElem (a.symm ▸ j.isLt),
    Option.map_some,Option.getD_some]
  change _ = (((r.h[i.val][j.val]'(by rw [a]; exact j.isLt) : ℕ) : ℤ) : ℝ) * _
  rw [Int.cast_natCast,← read_eq a,eq,shift]
  ring
theorem energy_shift : form (table r u) (shift r q) = -(L:ℝ)/12 := by
  have e := (data hf).2.2
  rw [signed (by simp [image,(shape h).2.2.2.2.1]) (data hf).1] at e
  have ht : (∑ i : E r, (Trace.get (image r q) i.val : ℝ)*Trace.get q i.val) +
      12*r.denom*(L:ℝ) = 0 := by exact_mod_cast e
  have he : (∑ i : E r, (Trace.get (image r q) i.val : ℝ)*Trace.get q i.val) =
      144*r.denom*form (table r u) (shift r q) := by
    rw [form,Offsets.dot,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← action_shift h hw hf i,shift]
    ring
  apply mul_left_cancel₀ (show (r.denom:ℝ) ≠ 0 by exact_mod_cast (shape h).1.ne')
  linarith only [he,ht]
theorem local_cost (m : ℝ) (hm : 16 ≤ m) (i : E r) :
    if readAt r.p i.val = 0 then
      shift r q i = valAt r r.b i ∧ 17 ≤ drift r u q m i
    else gap (table r u) (vec r) i = 0 ∧ cost r u q i = 0 := by
  have hd := den_pos h
  have hc := Four.connected hw
  have t := hf
  simp only [face,Bool.and_eq_true,List.all_eq_true] at t
  have f := t.2 i.val (List.mem_range.mpr i.isLt)
  have hh : r.h.map (Bounds.dot r.p) = mulRow r r.p := by
    apply List.map_congr_left
    intro a ha
    have ha' := (shape h).2.2.2.2.2 a ha
    have hp := (shape h).2.2.2.1
    rw [dot_nat hp ha',dot_nat ha' hp]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [hh,beq_iff_eq] at f
  let g := gap (table r u) (vec r) i
  let v := cost r u q i
  have eg : den r*g = 2*((r.c:ℝ) - valAt r (mulRow r r.p) i) := by
    unfold g gap
    rw [mul_left_comm,mul_sub,leading_eq h hw hc,action_vec h hw hc]
  have ev : 12 * den r * v = -12*(r.t:ℝ) - 2*r.p.sum*(Trace.get (image r q) i.val:ℝ) := by
    rw [← action_shift h hw hf i]
    unfold v cost
    field_simp
    unfold den
    ring
  split
  next a =>
    unfold readAt at a
    simp only [a,↓reduceIte] at f
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at f
    constructor
    · rw [shift,Trace.get,f.1.1,Int.cast_mul,Int.cast_natCast,valAt,readAt]
      norm_num
    have ea : 204 * (r.p.sum:ℝ)*r.denom ≤
        192 * (2*((r.c:ℝ) - valAt r (mulRow r r.p) i)) +
        (-12*(r.t:ℝ) - 2*r.p.sum*(Trace.get (image r q) i.val:ℝ)) := by
      unfold valAt readAt Trace.get image
      have ee := (Int.cast_le (R:=ℝ)).mpr f.2
      simp only [Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_sub,Int.cast_ofNat,Int.cast_natCast] at ee
      exact ee
    rw [← eg,← ev] at ea
    have h16 : 17 ≤ 16*g + v := by
      apply (mul_le_mul_iff_right₀ hd).mp
      unfold den at *
      linarith only [ea]
    exact h16.trans (add_le_add (mul_le_mul_of_nonneg_right hm (support_ineq h hw hc i)) le_rfl)
  next a =>
    unfold readAt at a
    simp only [a,↓reduceIte] at f
    simp only [Bool.and_eq_true,beq_iff_eq] at f
    constructor
    · apply mul_left_cancel₀ hd.ne'
      rw [mul_zero,eg]
      unfold valAt readAt
      exact_mod_cast f.1
    apply mul_left_cancel₀ (show 12 * den r ≠ 0 by positivity)
    rw [mul_zero,ev]
    unfold Trace.get image
    have ee := congrArg (fun x : ℤ => (x : ℝ)) f.2
    simp only [Int.cast_zero,Int.cast_mul,Int.cast_neg,Int.cast_sub,Int.cast_ofNat,Int.cast_natCast] at ee
    exact ee
variable {x : E r → ℝ} {m : ℝ}
omit hw in
theorem centered (hs : ∑ i, x i = m) : ∑ i, residual r q m x i = 0 := by
  have ez : ∑ i : E r, Trace.get q i.val = 0 :=
    (Trace.scale_sum (data hf).1).symm.trans (data hf).2.1
  simp only [residual,shift,Finset.sum_sub_distrib,hs,← Finset.mul_sum,(simplex h).2,
    ← Finset.sum_div,← Int.cast_sum,ez,Int.cast_zero,mul_one,sub_self,zero_div]
theorem expansion (hs : ∑ i, x i = m) :
    form (table r u) x =
    m^2 * (r.c / den r) - m * (r.t / den r) - L/12 -
    (∑ i, drift r u q m i * (x i - valAt r r.b i)) +
    form (table r u) (residual r q m x) := by
  let y := residual r q m x
  have hy : ∑ i, y i = 0 := centered h hf hs
  have ht : (r.t / den r : ℝ) = Offsets.dot (gap (table r u) (vec r)) (valAt r r.b) := by
    rw [div_eq_iff (den_pos h).ne',mul_comm,linear_eq h hw (Four.connected hw)]
  have hl : (r.c / den r : ℝ) = form (table r u) (vec r) := by
    rw [div_eq_iff (den_pos h).ne',mul_comm,leading_eq h hw (Four.connected hw)]
  have ez : (fun i => x i - m * vec r i) = fun i => shift r q i + 1 * y i := by
    funext i
    dsimp [y,residual]
    ring
  have hc : (∑ i, drift r u q m i * (x i - valAt r r.b i)) =
      m * Offsets.dot (gap (table r u) (vec r)) x -
      m * (r.t / den r) - 2 * Offsets.dot y (action (table r u) (shift r q)) := by
    calc
      _ = ∑ i, (m * (gap (table r u) (vec r) i * x i) -
          m * (gap (table r u) (vec r) i * valAt r r.b i) + cost r u q i * y i) := by
        apply Finset.sum_congr rfl
        intro i _
        have f := local_cost h hw hf 16 le_rfl i
        unfold drift
        split at f
        next a =>
          have hv : vec r i = 0 := by simp [vec,valAt,a]
          have ey : y i = x i - valAt r r.b i := by simp [y,residual,hv,f.1]
          rw [ey]
          ring
        next => rw [f.2]; ring
      _ = _ := by
        rw [ht]
        simp only [cost,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hy,
          mul_zero,Offsets.dot,mul_assoc]
        simp only [mul_comm (action (table r u) (shift r q) _)]
        ring
  rw [form_centered (H:=table r u) (symmetric _) (vec r) x _ hs,ez,
      form_expand (H:=table r u) (symmetric _),energy_shift h hw hf,hl,hc]
  unfold y
  ring
def Pinned (r : Row) (z : List ℕ) : Prop :=
  ∀ i : E r, readAt r.p i.val = 0 → readAt z i.val = readAt r.b i.val
theorem penalty {n : ℕ} {l : E r → ℤ} (hn : 16 ≤ n) (ha : admissible (RowBounds.B r) n l)
    (hp : ¬ Pinned r (RowList.pack r l)) :
    form (table r u) (liftInt l) ≤ (n:ℝ)^2 * (r.c / den r) - n * (r.t / den r) - L/12 - 17 := by
  have hm : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hs : ∑ i, (liftInt l i : ℝ) = n := by
    rw [show (liftInt l : E r → ℝ) = fun i => (l i : ℝ) from rfl,← Int.cast_sum,ha.1,Int.cast_natCast]
  have hy := centered h hf hs
  have hcurv := row_curvature hw (Four.connected hw) _ hy
  have hn0 : 0 ≤ ∑ i, (residual r q (n:ℝ) (liftInt l) i)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  let p := fun i => drift r u q n i * ((liftInt l i : ℝ) - valAt r r.b i)
  have bounds (i : E r) : (readAt r.b i.val : ℤ) ≤ l i := ha.2 i
  have nonneg (i : E r) : 0 ≤ p i := by
    have f := local_cost h hw hf n hm i
    split at f
    · apply mul_nonneg ((by norm_num : (0:ℝ) ≤ 17).trans f.2)
      apply sub_nonneg.mpr
      unfold liftInt valAt
      exact_mod_cast bounds i
    simp [p,drift,f]
  unfold Pinned at hp
  push Not at hp
  obtain ⟨i,hi,hb⟩ := hp
  rw [RowList.coord] at hb
  have h1 : (1:ℝ) ≤ liftInt l i - valAt r r.b i := by
    rw [le_sub_iff_add_le]
    unfold liftInt valAt
    exact_mod_cast (show 1 + (readAt r.b i.val:ℤ) ≤ l i by have := bounds i; omega)
  have h2 := local_cost h hw hf n hm i
  simp only [hi,↓reduceIte] at h2
  have hv : 17 ≤ ∑ j, p j := calc
    _ = (17:ℝ)*1 := by ring
    _ ≤ p i := mul_le_mul h2.2 h1 zero_le_one (by linarith only [h2.2])
    _ ≤ _ := Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i)
  rw [expansion h hw hf hs]
  unfold p at hv
  linarith only [hv,hcurv,hn0]
def minimaOK (r : Row) (q : List ℤ) (g54 w2 : ℤ) : Bool :=
  let is := (List.range r.b.length).filter fun i => readAt r.p i == 0
  let d : ℤ := (r.denom:ℤ)*r.p.sum
  let gs := is.map fun i => 108*((r.c:ℤ) - readAt (mulRow r r.p) i)
  let ws := is.map fun i => -12*(r.t:ℤ)-2*r.p.sum*Trace.get (image r q) i
  gs.all (fun a => g54*d ≤ a) && gs.contains (g54*d) &&
  ws.all (fun a => 6*w2*d ≤ a) && ws.contains (6*w2*d)
omit h hw hf in
theorem inactive_minima :
    minimaOK row000 [-15,12,12,12,-15,12,12,-15,-15] 189 5 = true ∧
    minimaOK row001 [-24,12,12,12,-24,-36,12,36] 47 8 = true ∧
    minimaOK row003 [-54,12,-54,12,36,12,36] 27 18 = true ∧
    minimaOK row004 [-12,12,-12,12,-12,12,-12,12] 189 4 = true := by
  decide +kernel
end Kemeny.Face
end FaceTheorySource
noncomputable section FourFormsSource
namespace Kemeny.FourOpt
open Four Bounds Face RowList Offsets RowBounds Switch Rounding
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {u : Witness} {m : ℕ} {x : List ℕ}
def goodS (m : ℕ) (x : List ℕ) : Prop :=
  let q := (m-4)/4
  ∃ a b c d : ℕ, x = [a,1,b,1,c,1,d,1] ∧ a+b+c+d+4 = m ∧ (q ≤ a ∧ a ≤ q+1) ∧ (q ≤ b ∧ b ≤ q+1) ∧ (q ≤ c ∧ c ≤ q+1) ∧ (q ≤ d ∧ d ≤ q+1)
theorem breakS (h : covers row004.b x) (hs : x.sum = m) (hp : Pinned row004 x) :
    ∃ a b c d : ℕ, x = [a,1,b,1,c,1,d,1] ∧ a+b+c+d+4 = m := by
  have hn : x.length = 8 := h.1
  obtain _|⟨a,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨x1,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨b,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨x3,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨c,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨x5,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨d,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨x7,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨z,x⟩ := x <;> [skip; simp at hn]
  have h1 : x1 = 1 := hp ⟨1,by decide⟩ rfl
  have h3 : x3 = 1 := hp ⟨3,by decide⟩ rfl
  have h5 : x5 = 1 := hp ⟨5,by decide⟩ rfl
  have h7 : x7 = 1 := hp ⟨7,by decide⟩ rfl
  subst x1 x3 x5 x7
  refine ⟨a,b,c,d,rfl,?_⟩
  simp only [List.sum_cons,List.sum_nil] at hs
  omega
theorem evalS {l : E row004 → ℤ} (hw : checkMatrix row004 u = true)
    (hl : admissible (RowBounds.B row004) m l) {a b c d : ℕ}
    (hx : pack row004 l = [a,1,b,1,c,1,d,1]) (hs : a+b+c+d+4 = m) :
    form (table row004 u) (liftInt l) =
      ((S m + lossS m - star m a b c d : ℚ) : ℝ) := by
  have he := RowList.scaled row004_ok hw hl
  rw [hx] at he
  apply mul_left_cancel₀ (show (row004.denom:ℝ) ≠ 0 by norm_num [row004])
  rw [he,← hs]
  simp only [S,sub_add_cancel,Rounding.star,row004,quad,mulRow,Bounds.dot,
    List.map_cons,List.map_nil,List.zipWith_cons_cons,List.zipWith_nil_left,List.sum_cons,List.sum_nil]
  push_cast
  ring
theorem legalS {a b c d : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hd : 3 ≤ d)
    (hs : a+b+c+d+4 = m) :
    admissible (RowBounds.B row004) m (unpack row004 [a,1,b,1,c,1,d,1]) := by
  rw [legal_iff (r:=row004) [a,1,b,1,c,1,d,1] rfl]
  simp only [row004,covers_cons,List.sum_cons,List.sum_nil]
  have he : covers [] [] := by simp [covers]
  simp only [he,and_true]
  omega
def goodP (m : ℕ) (x : List ℕ) : Prop :=
  ∃ a b : ℕ, x = [a,1,b,1,3,1,3] ∧ a+b+9 = m ∧ balanced a b
theorem breakP (h : covers row003.b x) (hs : x.sum = m) (hp : Pinned row003 x) :
    ∃ a b : ℕ, x = [a,1,b,1,3,1,3] ∧ a+b+9 = m := by
  have hn : x.length = 7 := h.1
  obtain _|⟨a,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨x1,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨b,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨x3,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨x4,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨x5,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨x6,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨z,x⟩ := x <;> [skip; simp at hn]
  have h1 : x1 = 1 := hp ⟨1,by decide⟩ rfl
  have h3 : x3 = 1 := hp ⟨3,by decide⟩ rfl
  have h4 : x4 = 3 := hp ⟨4,by decide⟩ rfl
  have h5 : x5 = 1 := hp ⟨5,by decide⟩ rfl
  have h6 : x6 = 3 := hp ⟨6,by decide⟩ rfl
  subst x1 x3 x4 x5 x6
  refine ⟨a,b,rfl,?_⟩
  simp only [List.sum_cons,List.sum_nil] at hs
  omega
theorem evalP {l : E row003 → ℤ} (hw : checkMatrix row003 u = true)
    (hl : admissible (RowBounds.B row003) m l) {a b : ℕ}
    (hx : pack row003 l = [a,1,b,1,3,1,3]) (hs : a+b+9 = m) :
    form (table row003 u) (liftInt l) =
      ((P m + lossP m - path a b : ℚ) : ℝ) := by
  have he := RowList.scaled row003_ok hw hl
  rw [hx] at he
  apply mul_left_cancel₀ (show (row003.denom:ℝ) ≠ 0 by norm_num [row003])
  rw [he,← hs]
  simp only [P,sub_add_cancel,path,diff,row003,quad,mulRow,Bounds.dot,
    List.map_cons,List.map_nil,List.zipWith_cons_cons,List.zipWith_nil_left,List.sum_cons,List.sum_nil]
  push_cast
  ring
theorem legalP {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hs : a+b+9 = m) :
    admissible (RowBounds.B row003) m (unpack row003 [a,1,b,1,3,1,3]) := by
  rw [legal_iff (r:=row003) [a,1,b,1,3,1,3] rfl]
  simp only [row003,covers_cons,List.sum_cons,List.sum_nil]
  have he : covers [] [] := by simp [covers]
  simp only [he,and_true]
  omega
def goodF (m : ℕ) (x : List ℕ) : Prop :=
  ∃ a b c : ℕ, x = [a,1,1,1,b,c,1,3] ∧ a+b+c+7 = m ∧ balanced a b ∧ optimalSum m (a+b)
theorem breakF (h : covers row001.b x) (hs : x.sum = m) (hp : Pinned row001 x) :
    ∃ a b c : ℕ, x = [a,1,1,1,b,c,1,3] ∧ a+b+c+7 = m := by
  have hn : x.length = 8 := h.1
  obtain _|⟨a,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨x1,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨x2,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨x3,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨b,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨c,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨x6,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨x7,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨z,x⟩ := x <;> [skip; simp at hn]
  have h1 : x1 = 1 := hp ⟨1,by decide⟩ rfl
  have h2 : x2 = 1 := hp ⟨2,by decide⟩ rfl
  have h3 : x3 = 1 := hp ⟨3,by decide⟩ rfl
  have h6 : x6 = 1 := hp ⟨6,by decide⟩ rfl
  have h7 : x7 = 3 := hp ⟨7,by decide⟩ rfl
  subst x1 x2 x3 x6 x7
  refine ⟨a,b,c,rfl,?_⟩
  simp only [List.sum_cons,List.sum_nil] at hs
  omega
theorem evalF {l : E row001 → ℤ} (hw : checkMatrix row001 u = true)
    (hl : admissible (RowBounds.B row001) m l) {a b c : ℕ}
    (hx : pack row001 l = [a,1,1,1,b,c,1,3]) (hs : a+b+c+7 = m) :
    form (table row001 u) (liftInt l) =
      ((F m + lossF m - fork m a b : ℚ) : ℝ) := by
  have he := RowList.scaled row001_ok hw hl
  rw [hx] at he
  apply mul_left_cancel₀ (show (row001.denom:ℝ) ≠ 0 by norm_num [row001])
  rw [he,← hs]
  simp only [F,sub_add_cancel,fork,target,diff,row001,quad,mulRow,Bounds.dot,
    List.map_cons,List.map_nil,List.zipWith_cons_cons,List.zipWith_nil_left,List.sum_cons,List.sum_nil]
  push_cast
  ring
theorem legalF {a b c : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (hs : a+b+c+7 = m) :
    admissible (RowBounds.B row001) m (unpack row001 [a,1,1,1,b,c,1,3]) := by
  rw [legal_iff (r:=row001) [a,1,1,1,b,c,1,3] rfl]
  simp only [row001,covers_cons,List.sum_cons,List.sum_nil]
  have he : covers [] [] := by simp [covers]
  simp only [he,and_true]
  omega
def goodT (m : ℕ) (x : List ℕ) : Prop :=
  ∃ a b c d : ℕ, x = [a,1,1,1,b,1,1,c,d] ∧ a+b+(c+d)+5 = m ∧ balanced (a+b) (c+d) ∧ balanced a b ∧ balanced c d
theorem breakT (h : covers row000.b x) (hs : x.sum = m) (hp : Pinned row000 x) :
    ∃ a b c d : ℕ, x = [a,1,1,1,b,1,1,c,d] ∧ a+b+(c+d)+5 = m := by
  have hn : x.length = 9 := h.1
  obtain _|⟨a,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨x1,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨x2,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨x3,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨b,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨x5,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨x6,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨c,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨d,x⟩ := x <;> [simp at hn; skip]
  obtain _|⟨z,x⟩ := x <;> [skip; simp at hn]
  have h1 : x1 = 1 := hp ⟨1,by decide⟩ rfl
  have h2 : x2 = 1 := hp ⟨2,by decide⟩ rfl
  have h3 : x3 = 1 := hp ⟨3,by decide⟩ rfl
  have h5 : x5 = 1 := hp ⟨5,by decide⟩ rfl
  have h6 : x6 = 1 := hp ⟨6,by decide⟩ rfl
  subst x1 x2 x3 x5 x6
  refine ⟨a,b,c,d,rfl,?_⟩
  simp only [List.sum_cons,List.sum_nil] at hs
  omega
theorem evalT {l : E row000 → ℤ} (hw : checkMatrix row000 u = true)
    (hl : admissible (RowBounds.B row000) m l) {a b c d : ℕ}
    (hx : pack row000 l = [a,1,1,1,b,1,1,c,d]) (hs : a+b+(c+d)+5 = m) :
    form (table row000 u) (liftInt l) =
      ((T m + lossT m - doubleTree a b c d : ℚ) : ℝ) := by
  have he := RowList.scaled row000_ok hw hl
  rw [hx] at he
  apply mul_left_cancel₀ (show (row000.denom:ℝ) ≠ 0 by norm_num [row000])
  rw [he,← hs]
  simp only [T,sub_add_cancel,doubleTree,diff,row000,quad,mulRow,Bounds.dot,
    List.map_cons,List.map_nil,List.zipWith_cons_cons,List.zipWith_nil_left,List.sum_cons,List.sum_nil]
  push_cast
  ring
theorem legalT {a b c d : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hd : 3 ≤ d)
    (hs : a+b+(c+d)+5 = m) :
    admissible (RowBounds.B row000) m (unpack row000 [a,1,1,1,b,1,1,c,d]) := by
  rw [legal_iff (r:=row000) [a,1,1,1,b,1,1,c,d] rfl]
  simp only [row000,covers_cons,List.sum_cons,List.sum_nil]
  have he : covers [] [] := by simp [covers]
  simp only [he,and_true]
  omega
end Kemeny.FourOpt
end FourFormsSource
noncomputable section FourOptSource
namespace Kemeny.FourOpt
open Four Bounds Face RowList Offsets RowBounds Switch Rounding
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {u : Witness} {m : ℕ} {x : List ℕ}
theorem boundS (hw : checkMatrix row004 u = true) {l : E row004 → ℤ}
    (hl : admissible (RowBounds.B row004) m l) (hm : 16 ≤ m) :
    form (table row004 u) (liftInt l) ≤ (S m : ℝ) ∧
    (form (table row004 u) (liftInt l) = (S m : ℝ) ↔ goodS m (pack row004 l)) := by
  have eq : goodS m (pack row004 l) → form (table row004 u) (liftInt l) = (S m : ℝ) := by
    rintro ⟨a,b,c,d,hx,hs,hb⟩
    rw [evalS hw hl hx hs,(star_min hs).2.mpr hb,add_sub_cancel_right]
  by_cases hp : Pinned row004 (pack row004 l)
  · obtain ⟨ht,hy⟩ := RowList.feasible hw hl
    obtain ⟨a,b,c,d,hx,hs⟩ := breakS ht hy hp
    obtain ⟨hn,he⟩ := star_min hs
    refine ⟨?_,?_,eq⟩
    · rw [evalS hw hl hx hs]
      exact_mod_cast (show S m + lossS m - star m a b c d ≤ S m by linarith only [hn])
    intro ht
    rw [evalS hw hl hx hs,Rat.cast_inj] at ht
    exact ⟨a,b,c,d,hx,hs,he.mp (by linarith only [ht])⟩
  have lt : form (table row004 u) (liftInt l) < (S m : ℝ) := by
    apply lt_of_le_of_lt (penalty row004_ok hw stationary_faces.2.2.2 hm hl hp)
    have hu : (lossS m : ℝ) ≤ 2 := by exact_mod_cast (lossS_bounds m).2
    unfold S
    push_cast
    norm_num [den,row004]
    linarith only [hu]
  exact ⟨lt.le,fun he => (lt.ne he).elim,eq⟩
theorem attainS (hm : 16 ≤ m) :
    ∃ l, admissible (RowBounds.B row004) m l ∧ goodS m (pack row004 l) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hs,he⟩ := star_attains hm
  refine ⟨_,legalS ha hb hc hd hs,?_⟩
  rw [RowList.recover (r:=row004) (x:=[a,1,b,1,c,1,d,1]) rfl]
  exact ⟨a,b,c,d,rfl,hs,(star_min hs).2.mp he⟩
theorem boundP (hw : checkMatrix row003 u = true) {l : E row003 → ℤ}
    (hl : admissible (RowBounds.B row003) m l) (hm : 16 ≤ m) :
    form (table row003 u) (liftInt l) ≤ (P m : ℝ) ∧
    (form (table row003 u) (liftInt l) = (P m : ℝ) ↔ goodP m (pack row003 l)) := by
  have eq : goodP m (pack row003 l) → form (table row003 u) (liftInt l) = (P m : ℝ) := by
    rintro ⟨a,b,hx,hs,hb⟩
    rw [evalP hw hl hx hs,(path_min hs).2.mpr hb,add_sub_cancel_right]
  by_cases hp : Pinned row003 (pack row003 l)
  · obtain ⟨ht,hy⟩ := RowList.feasible hw hl
    obtain ⟨a,b,hx,hs⟩ := breakP ht hy hp
    obtain ⟨hn,he⟩ := path_min hs
    refine ⟨?_,?_,eq⟩
    · rw [evalP hw hl hx hs]
      exact_mod_cast (show P m + lossP m - path a b ≤ P m by linarith only [hn])
    intro ht
    rw [evalP hw hl hx hs,Rat.cast_inj] at ht
    exact ⟨a,b,hx,hs,he.mp (by linarith only [ht])⟩
  have lt : form (table row003 u) (liftInt l) < (P m : ℝ) := by
    apply lt_of_le_of_lt (penalty row003_ok hw stationary_faces.2.2.1 hm hl hp)
    have hu : (lossP m : ℝ) ≤ 3/2 := by
      have t := (Rat.cast_le (K:=ℝ)).mpr (lossP_bounds m).2
      push_cast at t
      exact t
    unfold P
    push_cast
    norm_num [den,row003]
    linarith only [hu]
  exact ⟨lt.le,fun he => (lt.ne he).elim,eq⟩
theorem attainP (hm : 16 ≤ m) :
    ∃ l, admissible (RowBounds.B row003) m l ∧ goodP m (pack row003 l) := by
  obtain ⟨a,b,ha,hb,hs,he⟩ := path_attains hm
  refine ⟨_,legalP ha hb hs,?_⟩
  rw [RowList.recover (r:=row003) (x:=[a,1,b,1,3,1,3]) rfl]
  exact ⟨a,b,rfl,hs,(path_min hs).2.mp he⟩
theorem boundF (hw : checkMatrix row001 u = true) {l : E row001 → ℤ}
    (hl : admissible (RowBounds.B row001) m l) (hm : 16 ≤ m) :
    form (table row001 u) (liftInt l) ≤ (F m : ℝ) ∧
    (form (table row001 u) (liftInt l) = (F m : ℝ) ↔ goodF m (pack row001 l)) := by
  have eq : goodF m (pack row001 l) → form (table row001 u) (liftInt l) = (F m : ℝ) := by
    rintro ⟨a,b,c,hx,hs,hb⟩
    rw [evalF hw hl hx hs,(fork_min hm a b).2.mpr hb,add_sub_cancel_right]
  by_cases hp : Pinned row001 (pack row001 l)
  · obtain ⟨ht,hy⟩ := RowList.feasible hw hl
    obtain ⟨a,b,c,hx,hs⟩ := breakF ht hy hp
    obtain ⟨hn,he⟩ := fork_min hm a b
    refine ⟨?_,?_,eq⟩
    · rw [evalF hw hl hx hs]
      exact_mod_cast (show F m + lossF m - fork m a b ≤ F m by linarith only [hn])
    intro ht
    rw [evalF hw hl hx hs,Rat.cast_inj] at ht
    exact ⟨a,b,c,hx,hs,he.mp (by linarith only [ht])⟩
  have lt : form (table row001 u) (liftInt l) < (F m : ℝ) := by
    apply lt_of_le_of_lt (penalty row001_ok hw stationary_faces.2.1 hm hl hp)
    have hu : (lossF m : ℝ) ≤ 128/81 := by
      have t := (Rat.cast_le (K:=ℝ)).mpr (lossF_bounds m).2
      push_cast at t
      exact t
    unfold F
    push_cast
    norm_num [den,row001]
    linarith only [hu]
  exact ⟨lt.le,fun he => (lt.ne he).elim,eq⟩
theorem attainF (hm : 17 ≤ m) {s : ℕ} (ho : optimalSum m s) :
    ∃ l, admissible (RowBounds.B row001) m l ∧ goodF m (pack row001 l) ∧ readAt (pack row001 l) 5 + s + 7 = m := by
  obtain ⟨a,b,c,ha,hb,hc,ht,hs,he⟩ := fork_feasible hm ho
  refine ⟨_,legalF ha hb hc hs,?_⟩
  rw [RowList.recover (r:=row001) (x:=[a,1,1,1,b,c,1,3]) rfl]
  have hz : 16 ≤ m := by omega
  refine ⟨?_,show c+s+7=m by omega⟩
  exact ⟨a,b,c,rfl,hs,(fork_min hz a b).2.mp he⟩
theorem boundT (hw : checkMatrix row000 u = true) {l : E row000 → ℤ}
    (hl : admissible (RowBounds.B row000) m l) (hm : 16 ≤ m) :
    form (table row000 u) (liftInt l) ≤ (T m : ℝ) ∧
    (form (table row000 u) (liftInt l) = (T m : ℝ) ↔ goodT m (pack row000 l)) := by
  have eq : goodT m (pack row000 l) → form (table row000 u) (liftInt l) = (T m : ℝ) := by
    rintro ⟨a,b,c,d,hx,hs,hb⟩
    rw [evalT hw hl hx hs,(tree_min hs).2.mpr hb,add_sub_cancel_right]
  by_cases hp : Pinned row000 (pack row000 l)
  · obtain ⟨ht,hy⟩ := RowList.feasible hw hl
    obtain ⟨a,b,c,d,hx,hs⟩ := breakT ht hy hp
    obtain ⟨hn,he⟩ := tree_min hs
    refine ⟨?_,?_,eq⟩
    · rw [evalT hw hl hx hs]
      exact_mod_cast (show T m + lossT m - doubleTree a b c d ≤ T m by linarith only [hn])
    intro ht
    rw [evalT hw hl hx hs,Rat.cast_inj] at ht
    exact ⟨a,b,c,d,hx,hs,he.mp (by linarith only [ht])⟩
  have lt : form (table row000 u) (liftInt l) < (T m : ℝ) := by
    apply lt_of_le_of_lt (penalty row000_ok hw stationary_faces.1 hm hl hp)
    have hu : (lossT m : ℝ) ≤ 5/3 := by
      have t := (Rat.cast_le (K:=ℝ)).mpr (lossT_bounds m).2
      push_cast at t
      exact t
    unfold T
    push_cast
    norm_num [den,row000]
    linarith only [hu]
  exact ⟨lt.le,fun he => (lt.ne he).elim,eq⟩
theorem attainT (hm : 17 ≤ m) :
    ∃ l, admissible (RowBounds.B row000) m l ∧ goodT m (pack row000 l) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hs,he⟩ := tree_attains hm
  refine ⟨_,legalT ha hb hc hd hs,?_⟩
  rw [RowList.recover (r:=row000) (x:=[a,1,1,1,b,1,1,c,d]) rfl]
  exact ⟨a,b,c,d,rfl,hs,(tree_min hs).2.mp he⟩
end Kemeny.FourOpt
end FourOptSource
noncomputable section FourRivalsSource
namespace Kemeny.FourOpt
open Four Bounds RowList Offsets RowBounds Switch
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {u : Witness} {m : ℕ} {x : List ℕ}
variable {r : Row} {l : E r → ℤ}
theorem ceilings (h : check r = true) (hw : checkMatrix r u = true)
    (hl : admissible (B r) m l) :
    form (table r u) (liftInt l) ≤
      (((r.c : ℚ)/(r.denom*r.p.sum)*(m:ℚ)^2 - r.t/(r.denom*r.p.sum)*m : ℚ) : ℝ) := by
  have hs : ∑ i, (liftInt l i:ℝ) = m := by
    unfold liftInt
    rw [← Int.cast_sum,hl.1,Int.cast_natCast]
  have ge : ∀ i, valAt r r.b i ≤ (liftInt l i:ℝ) := by
    intro i
    unfold valAt liftInt
    exact_mod_cast (show (readAt r.b i.val:ℤ) ≤ l i from hl.2 i)
  have ht := bounded h hw (Four.connected hw) hs ge
  apply (mul_le_mul_iff_right₀ (den_pos h)).mp
  apply ht.trans_eq
  simp only [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast]
  have hd : (r.denom:ℝ) * r.p.sum ≠ 0 := (den_pos h).ne'
  unfold den
  rw [mul_sub,← mul_assoc,← mul_assoc _ (_ / _) (m:ℝ),
      mul_div_cancel₀ _ hd,mul_div_cancel₀ _ hd]
  ring
theorem exclude (h : check r = true) (hw : checkMatrix r u = true)
    (hl : admissible (B r) m l) (hm : 16 ≤ m)
    (nt : r.tag ≠ row000.tag) (nf : r.tag ≠ row001.tag)
    (np : r.tag ≠ row003.tag) (ns : r.tag ≠ row004.tag) :
    form (table r u) (liftInt l) < (best m : ℝ) := by
  have hk := ceilings h hw hl
  have hd : 0 < (r.denom:ℚ)*r.p.sum :=
    mul_pos (by exact_mod_cast (shape h).1) (by exact_mod_cast (shape h).2.1)
  simp only [check,Bool.and_eq_true] at h
  have cap := h.1.2
  simp only [row000,row001,row003,row004] at nt nf np ns
  simp only [top,beq_iff_eq,nt,nf,np,ns,↓reduceIte] at cap
  apply lt_of_le_of_lt hk
  rw [Rat.cast_lt]
  split at cap
  · simp only [Bool.and_eq_true,beq_iff_eq] at cap
    have hc : (r.c:ℚ)/(r.denom*r.p.sum) = 533/81 := by
      rw [div_eq_iff hd.ne']
      have eq : 81*(r.c:ℚ) = 533*(r.denom*r.p.sum) := by exact_mod_cast cap.1
      linarith only [eq]
    have ht : (r.t:ℚ)/(r.denom*r.p.sum) = 56/3 := by
      rw [div_eq_iff hd.ne']
      have eq : 3*(r.t:ℚ) = 56*(r.denom*r.p.sum) := by exact_mod_cast cap.2
      linarith only [eq]
    rw [hc,ht]
    apply lt_of_eq_of_lt _ ((discardE hm).trans_le (show max (S m) (F m) ≤ best m from
      max_le_max (le_max_left _ _) (le_max_left _ _)))
    ring
  simp only [Bool.and_eq_true,decide_eq_true_eq] at cap
  apply lt_of_lt_of_le _ (show S m ≤ best m from (le_max_left _ (P m)).trans (le_max_left _ _))
  apply discard106 hm
  · rw [div_le_iff₀ hd]
    have lt : 2*(r.c:ℚ) ≤ 13*(r.denom*r.p.sum) := by exact_mod_cast cap.1
    linarith only [lt]
  rw [← mul_div_assoc,← sub_div,div_le_iff₀ hd]
  have lt : 32*(r.c:ℚ) ≤ 179*(r.denom*r.p.sum) + 2*r.t := by exact_mod_cast cap.2
  linarith only [lt]
def U (m : ℕ) : ℚ := 13*(m:ℚ)^2/162-25*m/6+44
def V (m : ℕ) : ℚ := (m:ℚ)*(m-540)/324+95/4
theorem differences (m : ℕ) :
    P m - S m = 2*(m:ℚ)-141/2 + lossS m - lossP m ∧
    F m - P m = U m + lossP m - lossF m ∧
    T m - F m = V m + lossF m - lossT m := by
  unfold S P F T U V
  constructor
  · ring
  constructor <;> ring
theorem reversal_table :
    U 16 = -172/81 ∧ U 36 = -2 ∧ U 37 = -25/81 ∧ lossP 37 = 0 ∧
    U 38 = 125/81 ∧ lossP 38 = 3/2 ∧ U 39 = 32/9 ∧
    V 16 = -689/324 ∧ V 524 = -689/324 ∧ V 525 = -5/9 ∧ V 526 = 331/324 ∧
    lossF 525 = 8/9 ∧ lossF 526 = 32/81 ∧ lossT 525 = 0 ∧ lossT 526 = 19/12 ∧
    V 527 = 211/81 := by decide +kernel
theorem windows (hm : 16 ≤ m) :
    (m ≤ 36 → U m ≤ -2) ∧ (39 ≤ m → 32/9 ≤ U m ∧ U m < U (m+1)) ∧
    (m ≤ 524 → V m ≤ -689/324) ∧ (527 ≤ m → 211/81 ≤ V m ∧ V m < V (m+1)) := by
  have h : (16:ℚ) ≤ m := by exact_mod_cast hm
  unfold U V
  push_cast
  refine ⟨fun h1 => ?_,fun h2 => ?_,fun h3 => ?_,fun h4 => ?_⟩
  · have g : (m:ℚ) ≤ 36 := by exact_mod_cast h1
    nlinarith only [h,g,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]
  · have g : (39:ℚ) ≤ m := by exact_mod_cast h2
    constructor <;> nlinarith only [g,sq_nonneg ((m:ℚ)-39)]
  · have g : (m:ℚ) ≤ 524 := by exact_mod_cast h3
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]
  have g : (527:ℚ) ≤ m := by exact_mod_cast h4
  constructor <;> nlinarith only [g,sq_nonneg ((m:ℚ)-527)]
end Kemeny.FourOpt
end FourRivalsSource
noncomputable section RowIsoSource
namespace Kemeny.RowIso
open Four Bounds CoreCode Strand GraphK Doubling
variable {r s : Row} {u v : Witness}
def Same (r : Row) (u : Witness) (s : Row) (v : Witness) (x : E r → ℤ) (y : E s → ℤ) :=
  ∃ φ : Iso (model r u) (model s v), ∀ a, x a.1 = y (φ.toDart a).1
theorem classes {D V F W : Type} [Fintype D] [Fintype F] [DecidableEq V] [DecidableEq W]
    {G : DartGraph D V} {H : DartGraph F W} {hd : MinTwo G} {he : MinTwo H}
    (p : Iso (model r u) (core hd)) (q : Iso (model s v) (core he))
    (hg : G.Connected) (hh : H.Connected) (e : E r) :
    Nonempty (Iso G H) ↔ Same r u s v (lengths p) (lengths q) := by
  rw [classify (hd:=hd) (he:=he) hg hh (p.toDart (e,false))]
  constructor
  · rintro ⟨ψ,hψ⟩
    let θ := join (join p ψ) (invert q)
    refine ⟨θ,fun i => ?_⟩
    have h := dart_length q (fun _ => rfl) (θ.toDart i)
    have eq : q.toDart (θ.toDart i) = ψ.toDart (p.toDart i) := q.toDart.apply_symm_apply _
    rw [eq,hψ] at h
    have hp := dart_length p (fun _ => rfl) i
    have := length_pos p i.1
    have := length_pos q (θ.toDart i).1
    omega
  rintro ⟨θ,hθ⟩
  refine ⟨join (join (invert p) θ) q,?_⟩
  intro a
  obtain ⟨x,rfl⟩ := p.toDart.surjective a
  change depth he (q.toDart (θ.toDart (p.toDart.symm (p.toDart x)))) = _
  rw [Equiv.symm_apply_apply]
  have ht := dart_length q (fun _ => rfl) (θ.toDart x)
  have hs := dart_length p (fun _ => rfl) x
  rw [hθ x] at hs
  exact Nat.add_right_cancel (ht.symm.trans hs)
end Kemeny.RowIso
end RowIsoSource
noncomputable section DartPermSource
namespace Kemeny.DartPerm
open Bounds Four RowIso RowList Doubling Strand
variable {r s : Row} {u v : Witness}
def valid (t p : List ℕ) : Bool :=
  p.length == t.length && decide p.Nodup &&
    (List.range t.length).all fun i =>
      readAt p i < t.length &&
      readAt p (Bounds.rev i) == Bounds.rev (readAt p i) &&
      (List.range t.length).all fun j =>
        (readAt t i == readAt t j) == (readAt t (readAt p i) == readAt t (readAt p j))
def preserves (t p x y : List ℕ) : Bool :=
  (List.range t.length).all fun i => readAt x (i/2) == readAt y (readAt p i/2)
theorem half (i : Dart (E r)) : flat i / 2 = i.1.val := by
  rcases i with ⟨a,b⟩
  cases b <;> simp [flat]; omega
theorem lift_perm (hu : checkMatrix r u = true) (hv : checkMatrix s v = true)
    (ht : u.tails = v.tails) {p : List ℕ} (h : valid u.tails p = true) :
    ∃ φ : Iso (model r u) (model s v), ∀ a, flat (φ.toDart a) = readAt p (flat a) := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at h
  have f := (sizes hu).2.1
  have g := (sizes hv).2.1
  have e : q u = q v := congrArg List.length ht
  have lt (a : Dart (E r)) : flat a < u.tails.length := flat_lt f a
  have ex (a : Dart (E r)) : ∃ b : Dart (E s), flat b = readAt p (flat a) :=
    flat_onto g _ (by rw [← e];exact (h.2 _ (lt a)).1.1)
  choose τ hτ using ex
  have bij : Function.Bijective τ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,(dimension hu).trans (e.trans (dimension hv).symm)⟩
    intro a b hab
    have he := (hτ a).symm.trans (by rw [hab,hτ])
    have il : ∀ i : Dart (E r), flat i < p.length := fun i => h.1.1.symm ▸ lt i
    rw [readAt,readAt,List.getElem?_eq_getElem (il a),List.getElem?_eq_getElem (il b),
      Option.getD_some,Option.getD_some] at he
    exact flat_inj (h.1.2.getElem_inj_iff.mp he)
  refine ⟨⟨Equiv.ofBijective τ bij,?_,?_⟩,hτ⟩
  · intro i
    change τ _ = (model s v).rev (τ i)
    apply flat_inj
    rw [hτ,Four.flip,Four.flip,hτ]
    exact (h.2 _ (lt i)).1.2
  · intro i j
    change readAt u.tails (flat i) = readAt u.tails (flat j) ↔
      readAt v.tails (flat (τ i)) = readAt v.tails (flat (τ j))
    rw [← ht,hτ,hτ]
    have z := (h.2 _ (lt i)).2 _ (lt j)
    exact (beq_iff_eq.symm.trans ((iff_of_eq (congrArg (· = true) z)).trans beq_iff_eq))
theorem identifies (hu : checkMatrix r u = true) (hv : checkMatrix s v = true)
    (ht : u.tails = v.tails) {p x y : List ℕ} (h : valid u.tails p = true)
    (he : preserves u.tails p x y = true) :
    Same r u s v (unpack r x) (unpack s y) := by
  obtain ⟨φ,hφ⟩ := lift_perm hu hv ht h
  refine ⟨φ,fun i => ?_⟩
  have a := List.all_eq_true.mp he (flat i) (List.mem_range.mpr (flat_lt (sizes hu).2.1 i))
  rw [← hφ,half,half,beq_iff_eq] at a
  exact congrArg Nat.cast a
end Kemeny.DartPerm
end DartPermSource
noncomputable section FourPermSource
namespace Kemeny.FourOpt
open Four Bounds RowList Rounding DartPerm RowIso
variable {u v : Witness} {m : ℕ} {x y : List ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
def tailsS : List ℕ := [0,0,0,4,1,1,1,4,2,2,2,4,3,3,3,4]
private theorem permS_0 (hu : checkMatrix row004 u = true) (ht : u.tails = tailsS) (a b c d : ℕ) :
    Same row004 u row004 u (unpack row004 [a,1,b,1,c,1,d,1]) (unpack row004 [a,1,b,1,c,1,d,1]) := by
  apply identifies (p:=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsS,show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
private theorem permS_18 (hu : checkMatrix row004 u = true) (ht : u.tails = tailsS) (a b c d : ℕ) :
    Same row004 u row004 u (unpack row004 [a,1,b,1,c,1,d,1]) (unpack row004 [b,1,c,1,d,1,a,1]) := by
  apply identifies (p:=[12,13,14,15,0,1,2,3,4,5,6,7,8,9,10,11]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsS,show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
private theorem permS_4 (hu : checkMatrix row004 u = true) (ht : u.tails = tailsS) (a b c d : ℕ) :
    Same row004 u row004 u (unpack row004 [a,1,b,1,c,1,d,1]) (unpack row004 [a,1,c,1,d,1,b,1]) := by
  apply identifies (p:=[0,1,2,3,12,13,14,15,4,5,6,7,8,9,10,11]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsS,show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
private theorem permS_16 (hu : checkMatrix row004 u = true) (ht : u.tails = tailsS) (a b c d : ℕ) :
    Same row004 u row004 u (unpack row004 [a,1,b,1,c,1,d,1]) (unpack row004 [c,1,d,1,a,1,b,1]) := by
  apply identifies (p:=[8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsS,show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
private theorem permS_1 (hu : checkMatrix row004 u = true) (ht : u.tails = tailsS) (a b c d : ℕ) :
    Same row004 u row004 u (unpack row004 [a,1,b,1,c,1,d,1]) (unpack row004 [a,1,b,1,d,1,c,1]) := by
  apply identifies (p:=[0,1,2,3,4,5,6,7,12,13,14,15,8,9,10,11]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsS,show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
private theorem permS_13 (hu : checkMatrix row004 u = true) (ht : u.tails = tailsS) (a b c d : ℕ) :
    Same row004 u row004 u (unpack row004 [a,1,b,1,c,1,d,1]) (unpack row004 [b,1,d,1,a,1,c,1]) := by
  apply identifies (p:=[8,9,10,11,0,1,2,3,12,13,14,15,4,5,6,7]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsS,show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
private theorem permS_3 (hu : checkMatrix row004 u = true) (ht : u.tails = tailsS) (a b c d : ℕ) :
    Same row004 u row004 u (unpack row004 [a,1,b,1,c,1,d,1]) (unpack row004 [a,1,d,1,b,1,c,1]) := by
  apply identifies (p:=[0,1,2,3,8,9,10,11,12,13,14,15,4,5,6,7]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsS,show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
private theorem permS_9 (hu : checkMatrix row004 u = true) (ht : u.tails = tailsS) (a b c d : ℕ) :
    Same row004 u row004 u (unpack row004 [a,1,b,1,c,1,d,1]) (unpack row004 [d,1,a,1,b,1,c,1]) := by
  apply identifies (p:=[4,5,6,7,8,9,10,11,12,13,14,15,0,1,2,3]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsS,show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
private theorem permS_12 (hu : checkMatrix row004 u = true) (ht : u.tails = tailsS) (a b c d : ℕ) :
    Same row004 u row004 u (unpack row004 [a,1,b,1,c,1,d,1]) (unpack row004 [b,1,c,1,a,1,d,1]) := by
  apply identifies (p:=[8,9,10,11,0,1,2,3,4,5,6,7,12,13,14,15]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsS,show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
private theorem permS_2 (hu : checkMatrix row004 u = true) (ht : u.tails = tailsS) (a b c d : ℕ) :
    Same row004 u row004 u (unpack row004 [a,1,b,1,c,1,d,1]) (unpack row004 [a,1,c,1,b,1,d,1]) := by
  apply identifies (p:=[0,1,2,3,8,9,10,11,4,5,6,7,12,13,14,15]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsS,show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
private theorem permS_8 (hu : checkMatrix row004 u = true) (ht : u.tails = tailsS) (a b c d : ℕ) :
    Same row004 u row004 u (unpack row004 [a,1,b,1,c,1,d,1]) (unpack row004 [c,1,a,1,b,1,d,1]) := by
  apply identifies (p:=[4,5,6,7,8,9,10,11,0,1,2,3,12,13,14,15]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsS,show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
private theorem permS_6 (hu : checkMatrix row004 u = true) (ht : u.tails = tailsS) (a b c d : ℕ) :
    Same row004 u row004 u (unpack row004 [a,1,b,1,c,1,d,1]) (unpack row004 [b,1,a,1,c,1,d,1]) := by
  apply identifies (p:=[4,5,6,7,0,1,2,3,8,9,10,11,12,13,14,15]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsS,show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
def tailsP : List ℕ := [0,0,0,2,1,1,1,3,2,2,2,3,3,3]
private theorem permP_0 (hu : checkMatrix row003 u = true) (ht : u.tails = tailsP) (a b : ℕ) :
    Same row003 u row003 u (unpack row003 [a,1,b,1,3,1,3]) (unpack row003 [a,1,b,1,3,1,3]) := by
  apply identifies (p:=[0,1,2,3,4,5,6,7,8,9,10,11,12,13]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsP,show List.range 14 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
private theorem permP_1 (hu : checkMatrix row003 u = true) (ht : u.tails = tailsP) (a b : ℕ) :
    Same row003 u row003 u (unpack row003 [a,1,b,1,3,1,3]) (unpack row003 [b,1,a,1,3,1,3]) := by
  apply identifies (p:=[4,5,6,7,0,1,2,3,12,13,11,10,8,9]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsP,show List.range 14 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
def tailsF : List ℕ := [0,0,0,1,1,2,1,4,2,2,3,3,3,4,4,4]
private theorem permF_0 (hu : checkMatrix row001 u = true) (ht : u.tails = tailsF) (a b c : ℕ) :
    Same row001 u row001 u (unpack row001 [a,1,1,1,b,c,1,3]) (unpack row001 [a,1,1,1,b,c,1,3]) := by
  apply identifies (p:=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsF,show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
private theorem permF_1 (hu : checkMatrix row001 u = true) (ht : u.tails = tailsF) (a b c : ℕ) :
    Same row001 u row001 u (unpack row001 [a,1,1,1,b,c,1,3]) (unpack row001 [b,1,1,1,a,c,1,3]) := by
  apply identifies (p:=[8,9,5,4,3,2,6,7,0,1,10,11,12,13,14,15]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsF,show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
def tailsT : List ℕ := [0,0,0,1,1,2,1,3,2,2,3,4,3,5,4,4,5,5]
private theorem permT_0 (hu : checkMatrix row000 u = true) (ht : u.tails = tailsT) (a b c d : ℕ) :
    Same row000 u row000 u (unpack row000 [a,1,1,1,b,1,1,c,d]) (unpack row000 [a,1,1,1,b,1,1,c,d]) := by
  apply identifies (p:=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsT,show List.range 18 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
private theorem permT_1 (hu : checkMatrix row000 u = true) (ht : u.tails = tailsT) (a b c d : ℕ) :
    Same row000 u row000 u (unpack row000 [a,1,1,1,b,1,1,c,d]) (unpack row000 [a,1,1,1,b,1,1,d,c]) := by
  apply identifies (p:=[0,1,2,3,4,5,6,7,8,9,12,13,10,11,16,17,14,15]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsT,show List.range 18 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
private theorem permT_2 (hu : checkMatrix row000 u = true) (ht : u.tails = tailsT) (a b c d : ℕ) :
    Same row000 u row000 u (unpack row000 [a,1,1,1,b,1,1,c,d]) (unpack row000 [b,1,1,1,a,1,1,c,d]) := by
  apply identifies (p:=[8,9,5,4,3,2,6,7,0,1,10,11,12,13,14,15,16,17]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsT,show List.range 18 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
private theorem permT_3 (hu : checkMatrix row000 u = true) (ht : u.tails = tailsT) (a b c d : ℕ) :
    Same row000 u row000 u (unpack row000 [a,1,1,1,b,1,1,c,d]) (unpack row000 [b,1,1,1,a,1,1,d,c]) := by
  apply identifies (p:=[8,9,5,4,3,2,6,7,0,1,12,13,10,11,16,17,14,15]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsT,show List.range 18 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
private theorem permT_4 (hu : checkMatrix row000 u = true) (ht : u.tails = tailsT) (a b c d : ℕ) :
    Same row000 u row000 u (unpack row000 [a,1,1,1,b,1,1,c,d]) (unpack row000 [c,1,1,1,d,1,1,a,b]) := by
  apply identifies (p:=[14,15,11,10,12,13,7,6,16,17,3,2,4,5,0,1,8,9]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsT,show List.range 18 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
private theorem permT_5 (hu : checkMatrix row000 u = true) (ht : u.tails = tailsT) (a b c d : ℕ) :
    Same row000 u row000 u (unpack row000 [a,1,1,1,b,1,1,c,d]) (unpack row000 [d,1,1,1,c,1,1,a,b]) := by
  apply identifies (p:=[14,15,11,10,12,13,7,6,16,17,4,5,3,2,8,9,0,1]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsT,show List.range 18 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
private theorem permT_6 (hu : checkMatrix row000 u = true) (ht : u.tails = tailsT) (a b c d : ℕ) :
    Same row000 u row000 u (unpack row000 [a,1,1,1,b,1,1,c,d]) (unpack row000 [c,1,1,1,d,1,1,b,a]) := by
  apply identifies (p:=[16,17,13,12,10,11,7,6,14,15,3,2,4,5,0,1,8,9]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsT,show List.range 18 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
private theorem permT_7 (hu : checkMatrix row000 u = true) (ht : u.tails = tailsT) (a b c d : ℕ) :
    Same row000 u row000 u (unpack row000 [a,1,1,1,b,1,1,c,d]) (unpack row000 [d,1,1,1,c,1,1,b,a]) := by
  apply identifies (p:=[16,17,13,12,10,11,7,6,14,15,4,5,3,2,8,9,0,1]) hu hu rfl
  · rw [ht]; decide +kernel
  rw [ht]
  simp only [preserves,tailsT,show List.range 18 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] from rfl,List.length_cons,List.length_nil]
  norm_num [readAt]
def normS (m : ℕ) : List ℕ := [(m-4)/4,1,(m-3)/4,1,(m-2)/4,1,(m-1)/4,1]
theorem normalizeS (hu : checkMatrix row004 u = true) (ht : u.tails = tailsS)
    (hx : goodS m x) :
    Same row004 u row004 u (unpack row004 x) (unpack row004 (normS m)) := by
  obtain ⟨a,b,c,d,rfl,hs,hb⟩ := hx
  let q := (m-4)/4
  rcases hb with ⟨h1,h2,h3,h4⟩
  have ha : a = q ∨ a = q+1 := by unfold q; omega
  have hb : b = q ∨ b = q+1 := by unfold q; omega
  have hc : c = q ∨ c = q+1 := by unfold q; omega
  have hd : d = q ∨ d = q+1 := by unfold q; omega
  rcases hd with e0|e0 <;>
    rcases hc with e1|e1 <;>
      rcases hb with e2|e2 <;>
        rcases ha with e3|e3
  · have ey : normS m = [a,1,b,1,c,1,d,1] := by
      simp [normS]
      omega
    rw [ey]
    exact permS_0 hu ht a b c d
  · have ey : normS m = [b,1,c,1,d,1,a,1] := by
      simp [normS]
      omega
    rw [ey]
    exact permS_18 hu ht a b c d
  · have ey : normS m = [a,1,c,1,d,1,b,1] := by
      simp [normS]
      omega
    rw [ey]
    exact permS_4 hu ht a b c d
  · have ey : normS m = [c,1,d,1,a,1,b,1] := by
      simp [normS]
      omega
    rw [ey]
    exact permS_16 hu ht a b c d
  · have ey : normS m = [a,1,b,1,d,1,c,1] := by
      simp [normS]
      omega
    rw [ey]
    exact permS_1 hu ht a b c d
  · have ey : normS m = [b,1,d,1,a,1,c,1] := by
      simp [normS]
      omega
    rw [ey]
    exact permS_13 hu ht a b c d
  · have ey : normS m = [a,1,d,1,b,1,c,1] := by
      simp [normS]
      omega
    rw [ey]
    exact permS_3 hu ht a b c d
  · have ey : normS m = [d,1,a,1,b,1,c,1] := by
      simp [normS]
      omega
    rw [ey]
    exact permS_9 hu ht a b c d
  · have ey : normS m = [a,1,b,1,c,1,d,1] := by
      simp [normS]
      omega
    rw [ey]
    exact permS_0 hu ht a b c d
  · have ey : normS m = [b,1,c,1,a,1,d,1] := by
      simp [normS]
      omega
    rw [ey]
    exact permS_12 hu ht a b c d
  · have ey : normS m = [a,1,c,1,b,1,d,1] := by
      simp [normS]
      omega
    rw [ey]
    exact permS_2 hu ht a b c d
  · have ey : normS m = [c,1,a,1,b,1,d,1] := by
      simp [normS]
      omega
    rw [ey]
    exact permS_8 hu ht a b c d
  · have ey : normS m = [a,1,b,1,c,1,d,1] := by
      simp [normS]
      omega
    rw [ey]
    exact permS_0 hu ht a b c d
  · have ey : normS m = [b,1,a,1,c,1,d,1] := by
      simp [normS]
      omega
    rw [ey]
    exact permS_6 hu ht a b c d
  · have ey : normS m = [a,1,b,1,c,1,d,1] := by
      simp [normS]
      omega
    rw [ey]
    exact permS_0 hu ht a b c d
  · have ey : normS m = [a,1,b,1,c,1,d,1] := by
      simp [normS]
      omega
    rw [ey]
    exact permS_0 hu ht a b c d
def normP (m : ℕ) : List ℕ := [(m-9)/2,1,(m-8)/2,1,3,1,3]
theorem normalizeP (hu : checkMatrix row003 u = true) (ht : u.tails = tailsP)
    (hx : goodP m x) :
    Same row003 u row003 u (unpack row003 x) (unpack row003 (normP m)) := by
  obtain ⟨a,b,rfl,hs,hb⟩ := hx
  unfold balanced at hb
  rcases le_total a b with e0|e0
  · have ey : normP m = [a,1,b,1,3,1,3] := by
      simp [normP]
      omega
    rw [ey]
    exact permP_0 hu ht a b
  · have ey : normP m = [b,1,a,1,3,1,3] := by
      simp [normP]
      omega
    rw [ey]
    exact permP_1 hu ht a b
def normF (m s : ℕ) : List ℕ := [(m-7-s)/2,1,1,1,(m-6-s)/2,s,1,3]
theorem normalizeF (hu : checkMatrix row001 u = true) (ht : u.tails = tailsF)
    (hx : goodF m x) {s : ℕ} (es : readAt x 5 = s) :
    Same row001 u row001 u (unpack row001 x) (unpack row001 (normF m s)) := by
  obtain ⟨a,b,c,rfl,hs,hb⟩ := hx
  change c = s at es
  unfold balanced at hb
  rcases le_total a b with e0|e0
  · have ey : normF m s = [a,1,1,1,b,c,1,3] := by
      simp [normF]
      omega
    rw [ey]
    exact permF_0 hu ht a b c
  · have ey : normF m s = [b,1,1,1,a,c,1,3] := by
      simp [normF]
      omega
    rw [ey]
    exact permF_1 hu ht a b c
def normT (m : ℕ) : List ℕ := [((m-5)/2)/2,1,1,1,((m-5)/2+1)/2,1,1,((m-4)/2)/2,((m-4)/2+1)/2]
theorem normalizeT (hu : checkMatrix row000 u = true) (ht : u.tails = tailsT)
    (hx : goodT m x) :
    Same row000 u row000 u (unpack row000 x) (unpack row000 (normT m)) := by
  obtain ⟨a,b,c,d,rfl,hs,hb⟩ := hx
  unfold balanced at hb
  rcases le_total (a+b) (c+d) with e0|e0 <;>
    rcases le_total a b with e1|e1 <;>
      rcases le_total c d with e2|e2
  · have ey : normT m = [a,1,1,1,b,1,1,c,d] := by
      simp [normT]
      omega
    rw [ey]
    exact permT_0 hu ht a b c d
  · have ey : normT m = [a,1,1,1,b,1,1,d,c] := by
      simp [normT]
      omega
    rw [ey]
    exact permT_1 hu ht a b c d
  · have ey : normT m = [b,1,1,1,a,1,1,c,d] := by
      simp [normT]
      omega
    rw [ey]
    exact permT_2 hu ht a b c d
  · have ey : normT m = [b,1,1,1,a,1,1,d,c] := by
      simp [normT]
      omega
    rw [ey]
    exact permT_3 hu ht a b c d
  · have ey : normT m = [c,1,1,1,d,1,1,a,b] := by
      simp [normT]
      omega
    rw [ey]
    exact permT_4 hu ht a b c d
  · have ey : normT m = [d,1,1,1,c,1,1,a,b] := by
      simp [normT]
      omega
    rw [ey]
    exact permT_5 hu ht a b c d
  · have ey : normT m = [c,1,1,1,d,1,1,b,a] := by
      simp [normT]
      omega
    rw [ey]
    exact permT_6 hu ht a b c d
  · have ey : normT m = [d,1,1,1,c,1,1,b,a] := by
      simp [normT]
      omega
    rw [ey]
    exact permT_7 hu ht a b c d
end Kemeny.FourOpt
end FourPermSource
noncomputable section FourClassSource
namespace Kemeny.FourOpt
open Four Bounds RowList Rounding DartPerm RowIso
variable {u v : Witness} {m : ℕ} {x y : List ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open CoreCode Strand Doubling
theorem through {r : Row} {z : List ℕ} (et : u.tails = v.tails)
    (ha : Same r u r u (unpack r x) (unpack r z))
    (hb : Same r v r v (unpack r y) (unpack r z)) :
    Same r u r v (unpack r x) (unpack r y) := by
  obtain ⟨φ,f⟩ := ha
  obtain ⟨ψ,g⟩ := hb
  let θ : Iso (model r u) (model r v) :=
    ⟨Equiv.refl _,fun _ => rfl,by
      intro i j
      change readAt u.tails (flat i) = readAt u.tails (flat j) ↔
          readAt v.tails (flat i) = readAt v.tails (flat j)
      rw [et]⟩
  refine ⟨join (join φ θ) (invert ψ),fun i => ?_⟩
  change unpack r x i.1 = unpack r y (ψ.toDart.symm (φ.toDart i)).1
  rw [f,g,Equiv.apply_symm_apply]
theorem classS (hu : checkMatrix row004 u = true) (hv : checkMatrix row004 v = true)
    (ht : u.tails = tailsS) (hk : v.tails = tailsS)
    (hx : goodS m x) (hy : goodS m y) :
    Same row004 u row004 v (unpack row004 x) (unpack row004 y) :=
  through (ht.trans hk.symm) (normalizeS hu ht hx) (normalizeS hv hk hy)
theorem classP (hu : checkMatrix row003 u = true) (hv : checkMatrix row003 v = true)
    (ht : u.tails = tailsP) (hk : v.tails = tailsP)
    (hx : goodP m x) (hy : goodP m y) :
    Same row003 u row003 v (unpack row003 x) (unpack row003 y) :=
  through (ht.trans hk.symm) (normalizeP hu ht hx) (normalizeP hv hk hy)
theorem classF (hu : checkMatrix row001 u = true) (hv : checkMatrix row001 v = true)
    (ht : u.tails = tailsF) (hk : v.tails = tailsF)
    (hx : goodF m x) (hy : goodF m y) (h : readAt x 5 = readAt y 5) :
    Same row001 u row001 v (unpack row001 x) (unpack row001 y) :=
  through (ht.trans hk.symm) (normalizeF hu ht hx h) (normalizeF hv hk hy rfl)
theorem classT (hu : checkMatrix row000 u = true) (hv : checkMatrix row000 v = true)
    (ht : u.tails = tailsT) (hk : v.tails = tailsT)
    (hx : goodT m x) (hy : goodT m y) :
    Same row000 u row000 v (unpack row000 x) (unpack row000 y) :=
  through (ht.trans hk.symm) (normalizeT hu ht hx) (normalizeT hv hk hy)
theorem largest (hm : 26 ≤ m) (hx : goodF m x) (i : E row001) :
    readAt x i.val ≤ readAt x 5 := by
  obtain ⟨a,b,c,rfl,hs,hb,ho⟩ := hx
  unfold balanced at hb
  have hh : a+b ≤ 16*m/27-4+1 := by unfold optimalSum floorF at ho; omega
  have h : a ≤ c ∧ b ≤ c ∧ 3 ≤ c := by omega
  have hi : i.val < 8 := i.isLt
  change readAt _ i.val ≤ c
  generalize i.val = j at *
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readAt] <;> omega
theorem distinguish (hm : 16 ≤ m) (hx : goodF m x) (hy : goodF m y)
    (h : Same row001 u row001 v (unpack row001 x) (unpack row001 y)) :
    readAt x 5 = readAt y 5 := by
  by_contra hne
  have h26 : 26 ≤ m := by
    obtain ⟨a,b,c,rfl,hs,_,ho⟩ := hx
    obtain ⟨d,e,f,rfl,ht,_,hp⟩ := hy
    change c ≠ f at hne
    have := (fork_two_sums hm).mp ⟨_,_,ho,hp,by omega⟩
    omega
  obtain ⟨φ,hφ⟩ := h
  let j : Dart (E row001) := (⟨5,by decide⟩,false)
  apply hne
  apply le_antisymm
  · have e := Int.ofNat_inj.mp (hφ j)
    exact e.le.trans (largest h26 hy _)
  obtain ⟨i,hi⟩ := φ.toDart.surjective j
  have e := hφ i
  rw [hi] at e
  exact (Int.ofNat_inj.mp e).ge.trans (largest h26 hx _)
end Kemeny.FourOpt
end FourClassSource
