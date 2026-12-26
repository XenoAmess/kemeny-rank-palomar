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
noncomputable section RowNamesSource
namespace Kemeny.Roster
open Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
abbrev Label := Nat × List Nat × List Nat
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
def project (d : Label) := (d.1,d.2.1)
def pin (r : Row) :=
  if r.tag == row000.tag then row000 else
  if r.tag == row001.tag then row001 else
  if r.tag == row003.tag then row003 else
  if r.tag == row004.tag then row004 else
  r
def Included (r : Row) (w : Witness) : Prop :=
  (r.tag,w.tails,r.b) ∈ labels ∧ pin r = r ∧ check r = true ∧
    checkMatrix r w = true ∧ shortMax r = true ∧ shortMin r = true
end Kemeny.Roster
end RowNamesSource
noncomputable section SmallIsoSource
namespace Kemeny.Short
open Four Bounds Roster DartPerm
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
def orbit (t : List ℕ) (xs : List (List ℕ)) :=
  xs.all fun x => xs.all fun y => (permutations t.length).any fun p =>
    valid t p && preserves t p x y
def pointList (b : List ℕ) (m i : ℕ) : List ℕ :=
  (List.range b.length).map fun j => readAt b j + if j=i then m-b.sum else 0
def maxTest (m tag : ℕ) (xs : List (List ℕ)) : Bool :=
  labels.any fun (k,t,b) => k == tag && !xs.isEmpty && b.sum ≤ m &&
    xs.all (fun x => decide (x ∈ allocations b (m-b.sum))) && orbit t xs
def minTest (m tag : ℕ) (ix : List ℕ) : Bool :=
  labels.any fun (k,t,b) => k == tag && !ix.isEmpty && b.sum ≤ m &&
    ix.all (fun i => i < b.length) && orbit t (ix.map (pointList b m))
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
theorem max_cert : maxima.map Prod.fst = (List.range 8).map (· + 8) ∧
    ∀ v ∈ maxima, 0 < v.2.2.1 ∧ maxTest v.1 v.2.2.2.1 v.2.2.2.2 = true := by
  decide +kernel
theorem min_cert : minima.map Prod.fst = (List.range 10).map (· + 8) ∧
    ∀ v ∈ minima, 0 < v.2.2.1 ∧ minTest v.1 v.2.2.2.1 v.2.2.2.2 = true := by
  decide +kernel
theorem tail_label :
    (1010102122334354545,[0,1,0,1,0,2,1,2,2,3,3,4,3,5,4,5,4,5],[1,2,1,1,1,1,1,1,2]) ∈ labels := by
  decide +kernel
theorem orbital {r s : Row} {u v : Witness} (hu : checkMatrix r u = true)
    (hv : checkMatrix s v = true) (ht : u.tails = v.tails) {xs : List (List ℕ)}
    (h : orbit u.tails xs = true) {x y : List ℕ} (hx : x ∈ xs) (hy : y ∈ xs) :
    RowIso.Same r u s v (RowList.unpack r x) (RowList.unpack s y) := by
  simp only [orbit,List.all_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  obtain ⟨_,_,a,b⟩ := h x hx y hy
  exact identifies hu hv ht a b
theorem max_info {m num den tag : ℕ} {xs : List (List ℕ)}
    (e : (m,num,den,tag,xs) ∈ maxima) : 0 < den ∧ xs ≠ [] ∧
      ∃ t b, (tag,t,b) ∈ labels ∧ (∀ x ∈ xs, covers b x ∧ x.sum = m) ∧ orbit t xs = true := by
  obtain ⟨hd,h⟩ := max_cert.2 _ e
  obtain ⟨⟨k,t,b⟩,hk,a⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    Bool.not_eq_true'] at a
  obtain ⟨⟨⟨⟨rfl,hn⟩,hb⟩,hh⟩,ho⟩ := a
  refine ⟨hd,fun h => by simp [h] at hn,t,b,hk,?_,ho⟩
  intro x hx
  have z := (alloc_mem _ _ _).mp (hh x hx)
  exact ⟨z.1,by have := z.2;omega⟩
theorem min_info {m num den tag : ℕ} {ix : List ℕ}
    (e : (m,num,den,tag,ix) ∈ minima) : 0 < den ∧ ix ≠ [] ∧
      ∃ t b, (tag,t,b) ∈ labels ∧ b.sum ≤ m ∧ (∀ i ∈ ix, i < b.length) ∧
        orbit t (ix.map (pointList b m)) = true := by
  obtain ⟨hd,h⟩ := min_cert.2 _ e
  obtain ⟨⟨k,t,b⟩,hk,a⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    Bool.not_eq_true'] at a
  obtain ⟨⟨⟨⟨rfl,hn⟩,hb⟩,hh⟩,ho⟩ := a
  exact ⟨hd,fun h => by simp [h] at hn,t,b,hk,hb,hh,ho⟩
end Kemeny.Short
end SmallIsoSource
noncomputable section MinRowSource
namespace Kemeny.Four
open Bounds Doubling
variable {r : Row} {w : Witness}
def rayValue (r : Row) (m i : ℕ) :=
  let x := m-r.b.sum
  let u := mulRow r r.b
  dot u r.b + 2*x*readAt u i + x*x*entry r.h i i
def gradient (r : Row) (i : ℕ) :=
  2*(readAt (mulRow r r.b) i+(18-r.b.sum)*entry r.h i i)
def point (r : Row) (m : ℕ) (i j : E r) :=
  valAt r r.b j + (↑(m-r.b.sum) : ℝ) * if j = i then 1 else 0
theorem ray_value (h : check r = true) (hw : checkMatrix r w = true)
    (hc : (model r w).Connected) (m : ℕ) (i : E r) :
    (r.denom : ℝ) * Offsets.form (table r w) (point r m i) = rayValue r m i.val := by
  let e := fun j : E r => if j = i then (1 : ℝ) else 0
  have base := eval_quad h hw hc (x:=r.b) rfl
  rw [quad,cost_comm] at base
  have ha := congrFun (eval_row h hw hc (x:=r.b) rfl) i
  change (readAt (mulRow r r.b) i.val : ℝ) = _ at ha
  have hd := scaled_entry hw hc i i
  unfold nmat at hd
  have he : Offsets.dot e (Offsets.action (table r w) (valAt r r.b)) =
      Offsets.action (table r w) (valAt r r.b) i := by simp [Offsets.dot,e]
  have hh : Offsets.form (table r w) e = table r w i i := by
    simp [Offsets.form,Offsets.dot,Offsets.action,e]
  change (r.denom : ℝ) * Offsets.form (table r w)
    (fun j => valAt r r.b j + (↑(m-r.b.sum) : ℝ) * e j) = _
  rw [Offsets.form_expand (H:=table r w) (symmetric _) (valAt r r.b) e,he,hh,rayValue]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,base,ha,hd]
  ring
theorem short_min (ht : shortMin r = true) {m num den tag : ℕ} {idx : List ℕ}
    (e : (m,num,den,tag,idx) ∈ minima) (hm : r.b.sum ≤ m) (i : E r) :
    num * r.denom ≤ den * rayValue r m i.val ∧
      (den * rayValue r m i.val = num * r.denom ↔ tag = r.tag ∧ i.val ∈ idx) := by
  have hu := List.all_eq_true.mp ht (m,num,den,tag,idx) e
  dsimp only at hu
  rw [ite_eq_right (not_lt_of_ge hm)] at hu
  have hi := List.mem_range.mpr (show i.val < r.b.length from i.isLt)
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at hu
  have he : r.h.map (dot r.b) = mulRow r r.b :=
    congrArg (fun f => r.h.map f) (show dot r.b = fun y => dot y r.b from funext (cost_comm r.b))
  rw [he,cost_comm r.b] at hu
  change (∀ j ∈ List.range r.b.length, num*r.denom ≤ den * rayValue r m j) ∧
    (List.range r.b.length).filter (fun j => den * rayValue r m j == num*r.denom) =
    (if tag = r.tag then idx else []) at hu
  refine ⟨hu.1 _ hi,?_⟩
  have eq := congrArg (fun ys => i.val ∈ ys) hu.2
  by_cases k : tag = r.tag <;> simpa [hi,k] using iff_of_eq eq
theorem shift18 (h : check r = true) (x i : ℕ) :
    rayValue r (18+x) i =
    rayValue r 18 i + gradient r i*x + entry r.h i i*x*x := by
  unfold rayValue gradient
  rw [show 18+x-r.b.sum = 18-r.b.sum+x by have := (shape h).2.2.1; omega]
  ring
theorem tail_min (h : check r = true) (m : ℕ) (hm : 18 ≤ m) (i : E r) :
    (30*m*m+456*m)*r.denom ≤ 15*rayValue r m i.val + 890*r.denom ∧
    ((30*m*m+456*m)*r.denom = 15*rayValue r m i.val + 890*r.denom ↔
      r.tag = 1010102122334354545 ∧ i.val = 4) := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hm
  have ht := shift18 h x i.val
  simp only [check,Bool.and_eq_true,List.all_eq_true] at h
  have e := h.2 i.val (List.mem_range.mpr i.isLt)
  change bottom r.tag i.val r.denom (entry r.h i.val i.val) (rayValue r 18 i.val)
    (gradient r i.val) = true at e
  simp only [bottom,Bool.and_eq_true,beq_iff_eq] at e
  rw [ht]
  split at e
  next eq =>
    simp only [Bool.and_eq_true,beq_iff_eq] at e
    obtain ⟨⟨u,v⟩,y⟩ := e
    have f := congrArg (fun n : ℕ => n*x) v
    have k := congrArg (fun n : ℕ => n*x*x) y
    exact ⟨by linarith,iff_of_true (by linarith) eq⟩
  next ne =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨⟨u,v⟩,y⟩ := e
    have f := Nat.mul_le_mul_right x v
    have k := Nat.mul_le_mul_right x (Nat.mul_le_mul_right x y)
    exact ⟨by linarith,iff_of_false (by linarith) ne⟩
end Kemeny.Four
end MinRowSource
noncomputable section InvPart0Source
namespace Kemeny.Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def row000_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 4, 5, 5], 36, 11, [[72, 0, 34, 4, 16, 10, 20, 2, 12, 12, 10, 4, 10, 4, 6, 6, 6, 6], [0, 72, 34, 4, 16, 10, 20, 2, 12, 12, 10, 4, 10, 4, 6, 6, 6, 6], [4, 4, 38, 8, 20, 14, 24, 6, 16, 16, 14, 8, 14, 8, 10, 10, 10, 10], [34, 34, 32, 38, 14, 8, 18, 0, 10, 10, 8, 2, 8, 2, 4, 4, 4, 4], [10, 10, 8, 14, 38, 32, 18, 0, 34, 34, 8, 2, 8, 2, 4, 4, 4, 4], [16, 16, 14, 20, 8, 38, 24, 6, 4, 4, 14, 8, 14, 8, 10, 10, 10, 10], [2, 2, 0, 6, 6, 0, 34, 16, 2, 2, 24, 18, 24, 18, 20, 20, 20, 20], [20, 20, 18, 24, 24, 18, 16, 34, 20, 20, 6, 0, 6, 0, 2, 2, 2, 2], [12, 12, 10, 16, 4, 34, 20, 2, 72, 0, 10, 4, 10, 4, 6, 6, 6, 6], [12, 12, 10, 16, 4, 34, 20, 2, 0, 72, 10, 4, 10, 4, 6, 6, 6, 6], [4, 4, 2, 8, 8, 2, 0, 18, 4, 4, 38, 32, 14, 8, 34, 34, 10, 10], [10, 10, 8, 14, 14, 8, 6, 24, 10, 10, 8, 38, 20, 14, 4, 4, 16, 16], [4, 4, 2, 8, 8, 2, 0, 18, 4, 4, 14, 8, 38, 32, 10, 10, 34, 34], [10, 10, 8, 14, 14, 8, 6, 24, 10, 10, 20, 14, 8, 38, 16, 16, 4, 4], [6, 6, 4, 10, 10, 4, 2, 20, 6, 6, 4, 34, 16, 10, 72, 0, 12, 12], [6, 6, 4, 10, 10, 4, 2, 20, 6, 6, 4, 34, 16, 10, 0, 72, 12, 12], [6, 6, 4, 10, 10, 4, 2, 20, 6, 6, 16, 10, 4, 34, 12, 12, 72, 0], [6, 6, 4, 10, 10, 4, 2, 20, 6, 6, 16, 10, 4, 34, 12, 12, 0, 72]]⟩
theorem row000_inv : checkMatrix row000 row000_w = true := by decide +kernel
end Kemeny.Bounds
end InvPart0Source
noncomputable section SmallPart0Source
namespace Kemeny.Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem row000_small : (shortMax row000 && shortMin row000) = true := by decide +kernel
end Kemeny.Bounds
end SmallPart0Source
noncomputable section InvPart1Source
namespace Kemeny.Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def row001_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 4, 2, 2, 3, 3, 3, 4, 4, 4], 1536, 573, [[3152, 80, 1520, 272, 784, 496, 912, 240, 592, 592, 288, 288, 192, 480, 408, 408], [80, 3152, 1520, 272, 784, 496, 912, 240, 592, 592, 288, 288, 192, 480, 408, 408], [272, 272, 1712, 464, 976, 688, 1104, 432, 784, 784, 480, 480, 384, 672, 600, 600], [1520, 1520, 1424, 1712, 688, 400, 816, 144, 496, 496, 192, 192, 96, 384, 312, 312], [496, 496, 400, 688, 1712, 1424, 816, 144, 1520, 1520, 192, 192, 96, 384, 312, 312], [784, 784, 688, 976, 464, 1712, 1104, 432, 272, 272, 480, 480, 384, 672, 600, 600], [240, 240, 144, 432, 432, 144, 1584, 912, 240, 240, 960, 960, 864, 1152, 1080, 1080], [912, 912, 816, 1104, 1104, 816, 720, 1584, 912, 912, 96, 96, 0, 288, 216, 216], [592, 592, 496, 784, 272, 1520, 912, 240, 3152, 80, 288, 288, 192, 480, 408, 408], [592, 592, 496, 784, 272, 1520, 912, 240, 80, 3152, 288, 288, 192, 480, 408, 408], [288, 288, 192, 480, 480, 192, 96, 960, 288, 288, 3312, 240, 1680, 432, 744, 744], [288, 288, 192, 480, 480, 192, 96, 960, 288, 288, 240, 3312, 1680, 432, 744, 744], [480, 480, 384, 672, 672, 384, 288, 1152, 480, 480, 432, 432, 1872, 624, 936, 936], [192, 192, 96, 384, 384, 96, 0, 864, 192, 192, 1680, 1680, 1584, 1872, 648, 648], [408, 408, 312, 600, 600, 312, 216, 1080, 408, 408, 744, 744, 648, 936, 2592, 288], [408, 408, 312, 600, 600, 312, 216, 1080, 408, 408, 744, 744, 648, 936, 288, 2592]]⟩
theorem row001_inv : checkMatrix row001 row001_w = true := by decide +kernel
def row002_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 4, 5, 5], 54, 19, [[114, 6, 57, 12, 33, 15, 33, 15, 30, 3, 15, 6, 15, 6, 9, 9, 9, 9], [6, 114, 57, 12, 33, 15, 33, 15, 30, 3, 15, 6, 15, 6, 9, 9, 9, 9], [12, 12, 63, 18, 39, 21, 39, 21, 36, 9, 21, 12, 21, 12, 15, 15, 15, 15], [57, 57, 54, 63, 30, 12, 30, 12, 27, 0, 12, 3, 12, 3, 6, 6, 6, 6], [15, 15, 12, 21, 78, 6, 6, 42, 39, 12, 24, 15, 24, 15, 18, 18, 18, 18], [33, 33, 30, 39, 15, 78, 51, 6, 30, 3, 15, 6, 15, 6, 9, 9, 9, 9], [15, 15, 12, 21, 6, 42, 78, 6, 39, 12, 24, 15, 24, 15, 18, 18, 18, 18], [33, 33, 30, 39, 51, 6, 15, 78, 30, 3, 15, 6, 15, 6, 9, 9, 9, 9], [3, 3, 0, 9, 3, 12, 3, 12, 54, 27, 39, 30, 39, 30, 33, 33, 33, 33], [30, 30, 27, 36, 30, 39, 30, 39, 27, 54, 12, 3, 12, 3, 6, 6, 6, 6], [6, 6, 3, 12, 6, 15, 6, 15, 3, 30, 60, 51, 24, 15, 54, 54, 18, 18], [15, 15, 12, 21, 15, 24, 15, 24, 12, 39, 15, 60, 33, 24, 9, 9, 27, 27], [6, 6, 3, 12, 6, 15, 6, 15, 3, 30, 24, 15, 60, 51, 18, 18, 54, 54], [15, 15, 12, 21, 15, 24, 15, 24, 12, 39, 33, 24, 15, 60, 27, 27, 9, 9], [9, 9, 6, 15, 9, 18, 9, 18, 6, 33, 9, 54, 27, 18, 111, 3, 21, 21], [9, 9, 6, 15, 9, 18, 9, 18, 6, 33, 9, 54, 27, 18, 3, 111, 21, 21], [9, 9, 6, 15, 9, 18, 9, 18, 6, 33, 27, 18, 9, 54, 21, 21, 111, 3], [9, 9, 6, 15, 9, 18, 9, 18, 6, 33, 27, 18, 9, 54, 21, 21, 3, 111]]⟩
theorem row002_inv : checkMatrix row002 row002_w = true := by decide +kernel
def row003_w : Witness := ⟨[0, 0, 0, 2, 1, 1, 1, 3, 2, 2, 2, 3, 3, 3], 392, 152, [[840, 56, 420, 112, 56, 56, 28, 112, 189, 189, 238, 42, 91, 91], [56, 840, 420, 112, 56, 56, 28, 112, 189, 189, 238, 42, 91, 91], [112, 112, 476, 168, 112, 112, 84, 168, 245, 245, 294, 98, 147, 147], [420, 420, 392, 476, 28, 28, 0, 84, 161, 161, 210, 14, 63, 63], [56, 56, 28, 112, 840, 56, 420, 112, 91, 91, 42, 238, 189, 189], [56, 56, 28, 112, 56, 840, 420, 112, 91, 91, 42, 238, 189, 189], [112, 112, 84, 168, 112, 112, 476, 168, 147, 147, 98, 294, 245, 245], [28, 28, 0, 84, 420, 420, 392, 476, 63, 63, 14, 210, 161, 161], [189, 189, 161, 245, 91, 91, 63, 147, 665, 77, 273, 77, 126, 126], [189, 189, 161, 245, 91, 91, 63, 147, 77, 665, 273, 77, 126, 126], [42, 42, 14, 98, 238, 238, 210, 294, 77, 77, 420, 224, 273, 273], [238, 238, 210, 294, 42, 42, 14, 98, 273, 273, 224, 420, 77, 77], [91, 91, 63, 147, 189, 189, 161, 245, 126, 126, 77, 273, 665, 77], [91, 91, 63, 147, 189, 189, 161, 245, 126, 126, 77, 273, 77, 665]]⟩
theorem row003_inv : checkMatrix row003 row003_w = true := by decide +kernel
def row004_w : Witness := ⟨[0, 0, 0, 4, 1, 1, 1, 4, 2, 2, 2, 4, 3, 3, 3, 4], 64, 21, [[128, 0, 60, 8, 16, 16, 12, 24, 16, 16, 12, 24, 16, 16, 12, 24], [0, 128, 60, 8, 16, 16, 12, 24, 16, 16, 12, 24, 16, 16, 12, 24], [8, 8, 68, 16, 24, 24, 20, 32, 24, 24, 20, 32, 24, 24, 20, 32], [60, 60, 56, 68, 12, 12, 8, 20, 12, 12, 8, 20, 12, 12, 8, 20], [16, 16, 12, 24, 128, 0, 60, 8, 16, 16, 12, 24, 16, 16, 12, 24], [16, 16, 12, 24, 0, 128, 60, 8, 16, 16, 12, 24, 16, 16, 12, 24], [24, 24, 20, 32, 8, 8, 68, 16, 24, 24, 20, 32, 24, 24, 20, 32], [12, 12, 8, 20, 60, 60, 56, 68, 12, 12, 8, 20, 12, 12, 8, 20], [16, 16, 12, 24, 16, 16, 12, 24, 128, 0, 60, 8, 16, 16, 12, 24], [16, 16, 12, 24, 16, 16, 12, 24, 0, 128, 60, 8, 16, 16, 12, 24], [24, 24, 20, 32, 24, 24, 20, 32, 8, 8, 68, 16, 24, 24, 20, 32], [12, 12, 8, 20, 12, 12, 8, 20, 60, 60, 56, 68, 12, 12, 8, 20], [16, 16, 12, 24, 16, 16, 12, 24, 16, 16, 12, 24, 128, 0, 60, 8], [16, 16, 12, 24, 16, 16, 12, 24, 16, 16, 12, 24, 0, 128, 60, 8], [24, 24, 20, 32, 24, 24, 20, 32, 24, 24, 20, 32, 8, 8, 68, 16], [12, 12, 8, 20, 12, 12, 8, 20, 12, 12, 8, 20, 60, 60, 56, 68]]⟩
theorem row004_inv : checkMatrix row004 row004_w = true := by decide +kernel
def row005_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 3, 3, 4, 4, 4], 1536, 555, [[3216, 144, 1584, 336, 912, 432, 912, 432, 816, 144, 192, 192, 96, 384, 312, 312], [144, 3216, 1584, 336, 912, 432, 912, 432, 816, 144, 192, 192, 96, 384, 312, 312], [336, 336, 1776, 528, 1104, 624, 1104, 624, 1008, 336, 384, 384, 288, 576, 504, 504], [1584, 1584, 1488, 1776, 816, 336, 816, 336, 720, 48, 96, 96, 0, 288, 216, 216], [432, 432, 336, 624, 2224, 208, 176, 1232, 1104, 432, 480, 480, 384, 672, 600, 600], [912, 912, 816, 1104, 400, 2224, 1424, 176, 816, 144, 192, 192, 96, 384, 312, 312], [432, 432, 336, 624, 176, 1232, 2224, 208, 1104, 432, 480, 480, 384, 672, 600, 600], [912, 912, 816, 1104, 1424, 176, 400, 2224, 816, 144, 192, 192, 96, 384, 312, 312], [144, 144, 48, 336, 144, 432, 144, 432, 1584, 912, 960, 960, 864, 1152, 1080, 1080], [816, 816, 720, 1008, 816, 1104, 816, 1104, 720, 1584, 96, 96, 0, 288, 216, 216], [192, 192, 96, 384, 192, 480, 192, 480, 96, 960, 3312, 240, 1680, 432, 744, 744], [192, 192, 96, 384, 192, 480, 192, 480, 96, 960, 240, 3312, 1680, 432, 744, 744], [384, 384, 288, 576, 384, 672, 384, 672, 288, 1152, 432, 432, 1872, 624, 936, 936], [96, 96, 0, 288, 96, 384, 96, 384, 0, 864, 1680, 1680, 1584, 1872, 648, 648], [312, 312, 216, 504, 312, 600, 312, 600, 216, 1080, 744, 744, 648, 936, 2592, 288], [312, 312, 216, 504, 312, 600, 312, 600, 216, 1080, 744, 744, 648, 936, 288, 2592]]⟩
theorem row005_inv : checkMatrix row005 row005_w = true := by decide +kernel
def row006_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 5, 5, 5], 108, 37, [[228, 12, 114, 24, 66, 30, 66, 30, 60, 6, 30, 12, 30, 12, 24, 6, 12, 12], [12, 228, 114, 24, 66, 30, 66, 30, 60, 6, 30, 12, 30, 12, 24, 6, 12, 12], [24, 24, 126, 36, 78, 42, 78, 42, 72, 18, 42, 24, 42, 24, 36, 18, 24, 24], [114, 114, 108, 126, 60, 24, 60, 24, 54, 0, 24, 6, 24, 6, 18, 0, 6, 6], [30, 30, 24, 42, 156, 12, 12, 84, 78, 24, 48, 30, 48, 30, 42, 24, 30, 30], [66, 66, 60, 78, 30, 156, 102, 12, 60, 6, 30, 12, 30, 12, 24, 6, 12, 12], [30, 30, 24, 42, 12, 84, 156, 12, 78, 24, 48, 30, 48, 30, 42, 24, 30, 30], [66, 66, 60, 78, 102, 12, 30, 156, 60, 6, 30, 12, 30, 12, 24, 6, 12, 12], [6, 6, 0, 18, 6, 24, 6, 24, 108, 54, 78, 60, 78, 60, 72, 54, 60, 60], [60, 60, 54, 72, 60, 78, 60, 78, 54, 108, 24, 6, 24, 6, 18, 0, 6, 6], [12, 12, 6, 24, 12, 30, 12, 30, 6, 60, 156, 30, 12, 102, 78, 60, 66, 66], [30, 30, 24, 42, 30, 48, 30, 48, 24, 78, 12, 156, 84, 12, 42, 24, 30, 30], [12, 12, 6, 24, 12, 30, 12, 30, 6, 60, 12, 102, 156, 30, 78, 60, 66, 66], [30, 30, 24, 42, 30, 48, 30, 48, 24, 78, 84, 12, 12, 156, 42, 24, 30, 30], [6, 6, 0, 18, 6, 24, 6, 24, 0, 54, 24, 60, 24, 60, 126, 108, 114, 114], [24, 24, 18, 36, 24, 42, 24, 42, 18, 72, 42, 78, 42, 78, 36, 126, 24, 24], [12, 12, 6, 24, 12, 30, 12, 30, 6, 60, 30, 66, 30, 66, 24, 114, 228, 12], [12, 12, 6, 24, 12, 30, 12, 30, 6, 60, 30, 66, 30, 66, 24, 114, 12, 228]]⟩
theorem row006_inv : checkMatrix row006 row006_w = true := by decide +kernel
def row007_w : Witness := ⟨[0, 0, 0, 3, 1, 1, 1, 3, 2, 2, 2, 3, 3, 3], 2940, 927, [[5880, 0, 2730, 420, 588, 588, 378, 1008, 588, 588, 378, 1008, 882, 882], [0, 5880, 2730, 420, 588, 588, 378, 1008, 588, 588, 378, 1008, 882, 882], [420, 420, 3150, 840, 1008, 1008, 798, 1428, 1008, 1008, 798, 1428, 1302, 1302], [2730, 2730, 2520, 3150, 378, 378, 168, 798, 378, 378, 168, 798, 672, 672], [588, 588, 378, 1008, 5880, 0, 2730, 420, 588, 588, 378, 1008, 882, 882], [588, 588, 378, 1008, 0, 5880, 2730, 420, 588, 588, 378, 1008, 882, 882], [1008, 1008, 798, 1428, 420, 420, 3150, 840, 1008, 1008, 798, 1428, 1302, 1302], [378, 378, 168, 798, 2730, 2730, 2520, 3150, 378, 378, 168, 798, 672, 672], [588, 588, 378, 1008, 588, 588, 378, 1008, 5880, 0, 2730, 420, 882, 882], [588, 588, 378, 1008, 588, 588, 378, 1008, 0, 5880, 2730, 420, 882, 882], [1008, 1008, 798, 1428, 1008, 1008, 798, 1428, 420, 420, 3150, 840, 1302, 1302], [378, 378, 168, 798, 378, 378, 168, 798, 2730, 2730, 2520, 3150, 672, 672], [882, 882, 672, 1302, 882, 882, 672, 1302, 882, 882, 672, 1302, 4312, 392], [882, 882, 672, 1302, 882, 882, 672, 1302, 882, 882, 672, 1302, 392, 4312]]⟩
theorem row007_inv : checkMatrix row007 row007_w = true := by decide +kernel
def row008_w : Witness := ⟨[0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 4, 3, 3, 3, 4], 1280, 405, [[2560, 0, 1200, 160, 640, 240, 640, 240, 240, 240, 160, 400, 240, 240, 160, 400], [0, 2560, 1200, 160, 640, 240, 640, 240, 240, 240, 160, 400, 240, 240, 160, 400], [160, 160, 1360, 320, 800, 400, 800, 400, 400, 400, 320, 560, 400, 400, 320, 560], [1200, 1200, 1120, 1360, 560, 160, 560, 160, 160, 160, 80, 320, 160, 160, 80, 320], [240, 240, 160, 400, 1648, 224, 112, 736, 480, 480, 400, 640, 480, 480, 400, 640], [640, 640, 560, 800, 256, 1648, 1024, 112, 240, 240, 160, 400, 240, 240, 160, 400], [240, 240, 160, 400, 112, 736, 1648, 224, 480, 480, 400, 640, 480, 480, 400, 640], [640, 640, 560, 800, 1024, 112, 256, 1648, 240, 240, 160, 400, 240, 240, 160, 400], [240, 240, 160, 400, 240, 480, 240, 480, 2560, 0, 1200, 160, 320, 320, 240, 480], [240, 240, 160, 400, 240, 480, 240, 480, 0, 2560, 1200, 160, 320, 320, 240, 480], [400, 400, 320, 560, 400, 640, 400, 640, 160, 160, 1360, 320, 480, 480, 400, 640], [160, 160, 80, 320, 160, 400, 160, 400, 1200, 1200, 1120, 1360, 240, 240, 160, 400], [240, 240, 160, 400, 240, 480, 240, 480, 320, 320, 240, 480, 2560, 0, 1200, 160], [240, 240, 160, 400, 240, 480, 240, 480, 320, 320, 240, 480, 0, 2560, 1200, 160], [400, 400, 320, 560, 400, 640, 400, 640, 480, 480, 400, 640, 160, 160, 1360, 320], [160, 160, 80, 320, 160, 400, 160, 400, 240, 240, 160, 400, 1200, 1200, 1120, 1360]]⟩
theorem row008_inv : checkMatrix row008 row008_w = true := by decide +kernel
def row009_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 4, 5, 5], 108, 35, [[216, 0, 102, 12, 54, 18, 54, 18, 30, 30, 36, 18, 36, 18, 24, 24, 24, 24], [0, 216, 102, 12, 54, 18, 54, 18, 30, 30, 36, 18, 36, 18, 24, 24, 24, 24], [12, 12, 114, 24, 66, 30, 66, 30, 42, 42, 48, 30, 48, 30, 36, 36, 36, 36], [102, 102, 96, 114, 48, 12, 48, 12, 24, 24, 30, 12, 30, 12, 18, 18, 18, 18], [18, 18, 12, 30, 132, 24, 12, 48, 84, 12, 66, 48, 42, 24, 54, 54, 30, 30], [54, 54, 48, 66, 24, 132, 84, 12, 12, 48, 30, 12, 42, 24, 18, 18, 30, 30], [18, 18, 12, 30, 12, 48, 132, 24, 12, 84, 42, 24, 66, 48, 30, 30, 54, 54], [54, 54, 48, 66, 84, 12, 24, 132, 48, 12, 42, 24, 30, 12, 30, 30, 18, 18], [30, 30, 24, 42, 48, 12, 12, 84, 132, 24, 30, 12, 66, 48, 18, 18, 54, 54], [30, 30, 24, 42, 12, 84, 48, 12, 24, 132, 66, 48, 30, 12, 54, 54, 18, 18], [18, 18, 12, 30, 12, 48, 24, 24, 48, 12, 114, 96, 30, 12, 102, 102, 18, 18], [36, 36, 30, 48, 30, 66, 42, 42, 66, 30, 24, 114, 48, 30, 12, 12, 36, 36], [18, 18, 12, 30, 24, 24, 12, 48, 12, 48, 30, 12, 114, 96, 18, 18, 102, 102], [36, 36, 30, 48, 42, 42, 30, 66, 30, 66, 48, 30, 24, 114, 36, 36, 12, 12], [24, 24, 18, 36, 18, 54, 30, 30, 54, 18, 12, 102, 36, 18, 216, 0, 24, 24], [24, 24, 18, 36, 18, 54, 30, 30, 54, 18, 12, 102, 36, 18, 0, 216, 24, 24], [24, 24, 18, 36, 30, 30, 18, 54, 18, 54, 36, 18, 12, 102, 24, 24, 216, 0], [24, 24, 18, 36, 30, 30, 18, 54, 18, 54, 36, 18, 12, 102, 24, 24, 0, 216]]⟩
theorem row009_inv : checkMatrix row009 row009_w = true := by decide +kernel
def row010_w : Witness := ⟨[0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 3, 3, 4, 3, 4], 640, 195, [[1280, 0, 600, 80, 320, 120, 320, 120, 80, 80, 40, 160, 80, 200, 80, 200], [0, 1280, 600, 80, 320, 120, 320, 120, 80, 80, 40, 160, 80, 200, 80, 200], [80, 80, 680, 160, 400, 200, 400, 200, 160, 160, 120, 240, 160, 280, 160, 280], [600, 600, 560, 680, 280, 80, 280, 80, 40, 40, 0, 120, 40, 160, 40, 160], [120, 120, 80, 200, 824, 112, 56, 368, 200, 200, 160, 280, 200, 320, 200, 320], [320, 320, 280, 400, 128, 824, 512, 56, 80, 80, 40, 160, 80, 200, 80, 200], [120, 120, 80, 200, 56, 368, 824, 112, 200, 200, 160, 280, 200, 320, 200, 320], [320, 320, 280, 400, 512, 56, 128, 824, 80, 80, 40, 160, 80, 200, 80, 200], [80, 80, 40, 160, 80, 200, 80, 200, 1280, 0, 600, 80, 320, 120, 320, 120], [80, 80, 40, 160, 80, 200, 80, 200, 0, 1280, 600, 80, 320, 120, 320, 120], [160, 160, 120, 240, 160, 280, 160, 280, 80, 80, 680, 160, 400, 200, 400, 200], [40, 40, 0, 120, 40, 160, 40, 160, 600, 600, 560, 680, 280, 80, 280, 80], [200, 200, 160, 280, 200, 320, 200, 320, 120, 120, 80, 200, 824, 112, 56, 368], [80, 80, 40, 160, 80, 200, 80, 200, 320, 320, 280, 400, 128, 824, 512, 56], [200, 200, 160, 280, 200, 320, 200, 320, 120, 120, 80, 200, 56, 368, 824, 112], [80, 80, 40, 160, 80, 200, 80, 200, 320, 320, 280, 400, 512, 56, 128, 824]]⟩
theorem row010_inv : checkMatrix row010 row010_w = true := by decide +kernel
def row011_w : Witness := ⟨[0, 0, 0, 1, 1, 3, 1, 3, 2, 2, 2, 3, 3, 3], 210, 72, [[420, 0, 195, 30, 105, 45, 105, 45, 36, 36, 21, 66, 57, 57], [0, 420, 195, 30, 105, 45, 105, 45, 36, 36, 21, 66, 57, 57], [30, 30, 225, 60, 135, 75, 135, 75, 66, 66, 51, 96, 87, 87], [195, 195, 180, 225, 90, 30, 90, 30, 21, 21, 6, 51, 42, 42], [45, 45, 30, 75, 270, 60, 30, 120, 81, 81, 66, 111, 102, 102], [105, 105, 90, 135, 45, 270, 165, 30, 36, 36, 21, 66, 57, 57], [45, 45, 30, 75, 30, 120, 270, 60, 81, 81, 66, 111, 102, 102], [105, 105, 90, 135, 165, 30, 45, 270, 36, 36, 21, 66, 57, 57], [36, 36, 21, 66, 36, 81, 36, 81, 429, 9, 204, 39, 72, 72], [36, 36, 21, 66, 36, 81, 36, 81, 9, 429, 204, 39, 72, 72], [66, 66, 51, 96, 66, 111, 66, 111, 39, 39, 234, 69, 102, 102], [21, 21, 6, 51, 21, 66, 21, 66, 204, 204, 189, 234, 57, 57], [57, 57, 42, 87, 57, 102, 57, 102, 72, 72, 57, 102, 317, 37], [57, 57, 42, 87, 57, 102, 57, 102, 72, 72, 57, 102, 37, 317]]⟩
theorem row011_inv : checkMatrix row011 row011_w = true := by decide +kernel
def row012_w : Witness := ⟨[0, 0, 0, 2, 1, 1, 1, 2, 2, 2, 2, 2], 24, 8, [[48, 0, 22, 4, 4, 4, 2, 8, 7, 7, 7, 7], [0, 48, 22, 4, 4, 4, 2, 8, 7, 7, 7, 7], [4, 4, 26, 8, 8, 8, 6, 12, 11, 11, 11, 11], [22, 22, 20, 26, 2, 2, 0, 6, 5, 5, 5, 5], [4, 4, 2, 8, 48, 0, 22, 4, 7, 7, 7, 7], [4, 4, 2, 8, 0, 48, 22, 4, 7, 7, 7, 7], [8, 8, 6, 12, 4, 4, 26, 8, 11, 11, 11, 11], [2, 2, 0, 6, 22, 22, 20, 26, 5, 5, 5, 5], [7, 7, 5, 11, 7, 7, 5, 11, 35, 5, 10, 10], [7, 7, 5, 11, 7, 7, 5, 11, 5, 35, 10, 10], [7, 7, 5, 11, 7, 7, 5, 11, 10, 10, 35, 5], [7, 7, 5, 11, 7, 7, 5, 11, 10, 10, 5, 35]]⟩
theorem row012_inv : checkMatrix row012 row012_w = true := by decide +kernel
def row013_w : Witness := ⟨[0, 0, 0, 2, 1, 1, 1, 3, 2, 3, 2, 3, 2, 3], 1176, 386, [[2352, 0, 1092, 168, 196, 196, 112, 364, 448, 252, 448, 252, 448, 252], [0, 2352, 1092, 168, 196, 196, 112, 364, 448, 252, 448, 252, 448, 252], [168, 168, 1260, 336, 364, 364, 280, 532, 616, 420, 616, 420, 616, 420], [1092, 1092, 1008, 1260, 112, 112, 28, 280, 364, 168, 364, 168, 364, 168], [196, 196, 112, 364, 2352, 0, 1092, 168, 252, 448, 252, 448, 252, 448], [196, 196, 112, 364, 0, 2352, 1092, 168, 252, 448, 252, 448, 252, 448], [364, 364, 280, 532, 168, 168, 1260, 336, 420, 616, 420, 616, 420, 616], [112, 112, 28, 280, 1092, 1092, 1008, 1260, 168, 364, 168, 364, 168, 364], [252, 252, 168, 420, 448, 448, 364, 616, 1582, 210, 259, 651, 259, 651], [448, 448, 364, 616, 252, 252, 168, 420, 210, 1582, 651, 259, 651, 259], [252, 252, 168, 420, 448, 448, 364, 616, 259, 651, 1582, 210, 259, 651], [448, 448, 364, 616, 252, 252, 168, 420, 651, 259, 210, 1582, 651, 259], [252, 252, 168, 420, 448, 448, 364, 616, 259, 651, 259, 651, 1582, 210], [448, 448, 364, 616, 252, 252, 168, 420, 651, 259, 651, 259, 210, 1582]]⟩
theorem row013_inv : checkMatrix row013 row013_w = true := by decide +kernel
def row014_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 5, 5, 5], 216, 68, [[432, 0, 204, 24, 108, 36, 108, 36, 60, 60, 72, 36, 72, 36, 60, 24, 36, 36], [0, 432, 204, 24, 108, 36, 108, 36, 60, 60, 72, 36, 72, 36, 60, 24, 36, 36], [24, 24, 228, 48, 132, 60, 132, 60, 84, 84, 96, 60, 96, 60, 84, 48, 60, 60], [204, 204, 192, 228, 96, 24, 96, 24, 48, 48, 60, 24, 60, 24, 48, 12, 24, 24], [36, 36, 24, 60, 270, 36, 18, 108, 150, 42, 144, 54, 72, 90, 96, 60, 72, 72], [108, 108, 96, 132, 45, 270, 171, 18, 33, 87, 54, 45, 90, 27, 60, 24, 36, 36], [36, 36, 24, 60, 18, 108, 270, 36, 42, 150, 72, 90, 144, 54, 96, 60, 72, 72], [108, 108, 96, 132, 171, 18, 45, 270, 87, 33, 90, 27, 54, 45, 60, 24, 36, 36], [60, 60, 48, 84, 87, 42, 33, 150, 291, 21, 42, 87, 150, 33, 84, 48, 60, 60], [60, 60, 48, 84, 33, 150, 87, 42, 21, 291, 150, 33, 42, 87, 84, 48, 60, 60], [36, 36, 24, 60, 45, 54, 27, 90, 33, 87, 270, 45, 18, 171, 132, 96, 108, 108], [72, 72, 60, 96, 54, 144, 90, 72, 150, 42, 36, 270, 108, 18, 60, 24, 36, 36], [36, 36, 24, 60, 27, 90, 45, 54, 87, 33, 18, 171, 270, 45, 132, 96, 108, 108], [72, 72, 60, 96, 90, 72, 54, 144, 42, 150, 108, 18, 36, 270, 60, 24, 36, 36], [24, 24, 12, 48, 24, 60, 24, 60, 48, 48, 24, 96, 24, 96, 228, 192, 204, 204], [60, 60, 48, 84, 60, 96, 60, 96, 84, 84, 60, 132, 60, 132, 48, 228, 24, 24], [36, 36, 24, 60, 36, 72, 36, 72, 60, 60, 36, 108, 36, 108, 24, 204, 432, 0], [36, 36, 24, 60, 36, 72, 36, 72, 60, 60, 36, 108, 36, 108, 24, 204, 0, 432]]⟩
theorem row014_inv : checkMatrix row014 row014_w = true := by decide +kernel
def row015_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 4, 2, 4, 2, 4, 3, 3, 3, 4], 14720, 4945, [[29440, 0, 13800, 1840, 7360, 2760, 7360, 2760, 4600, 3680, 4600, 3680, 2760, 2760, 1840, 4600], [0, 29440, 13800, 1840, 7360, 2760, 7360, 2760, 4600, 3680, 4600, 3680, 2760, 2760, 1840, 4600], [1840, 1840, 15640, 3680, 9200, 4600, 9200, 4600, 6440, 5520, 6440, 5520, 4600, 4600, 3680, 6440], [13800, 13800, 12880, 15640, 6440, 1840, 6440, 1840, 3680, 2760, 3680, 2760, 1840, 1840, 920, 3680], [2760, 2760, 1840, 4600, 18440, 3600, 1800, 7440, 10560, 4520, 10560, 4520, 4880, 4880, 3960, 6720], [7360, 7360, 6440, 9200, 3200, 18440, 11520, 1800, 3000, 4640, 3000, 4640, 3080, 3080, 2160, 4920], [2760, 2760, 1840, 4600, 1800, 7440, 18440, 3600, 4160, 8360, 4160, 8360, 6160, 6160, 5240, 8000], [7360, 7360, 6440, 9200, 11520, 1800, 3200, 18440, 6200, 2720, 6200, 2720, 2440, 2440, 1520, 4280], [3680, 3680, 2760, 5520, 4640, 4520, 2720, 8360, 20312, 2496, 2648, 8384, 5800, 5800, 4880, 7640], [4600, 4600, 3680, 6440, 3000, 10560, 6200, 4160, 1904, 20312, 10736, 2648, 3520, 3520, 2600, 5360], [3680, 3680, 2760, 5520, 4640, 4520, 2720, 8360, 2648, 8384, 20312, 2496, 5800, 5800, 4880, 7640], [4600, 4600, 3680, 6440, 3000, 10560, 6200, 4160, 10736, 2648, 1904, 20312, 3520, 3520, 2600, 5360], [2760, 2760, 1840, 4600, 3080, 4880, 2440, 6160, 3520, 5800, 3520, 5800, 29840, 400, 14200, 2240], [2760, 2760, 1840, 4600, 3080, 4880, 2440, 6160, 3520, 5800, 3520, 5800, 400, 29840, 14200, 2240], [4600, 4600, 3680, 6440, 4920, 6720, 4280, 8000, 5360, 7640, 5360, 7640, 2240, 2240, 16040, 4080], [1840, 1840, 920, 3680, 2160, 3960, 1520, 5240, 2600, 4880, 2600, 4880, 14200, 14200, 13280, 16040]]⟩
theorem row015_inv : checkMatrix row015 row015_w = true := by decide +kernel
def row016_w : Witness := ⟨[0, 0, 0, 3, 1, 1, 1, 3, 2, 3, 2, 3, 2, 3], 980, 323, [[1960, 0, 910, 140, 196, 196, 126, 336, 238, 308, 238, 308, 238, 308], [0, 1960, 910, 140, 196, 196, 126, 336, 238, 308, 238, 308, 238, 308], [140, 140, 1050, 280, 336, 336, 266, 476, 378, 448, 378, 448, 378, 448], [910, 910, 840, 1050, 126, 126, 56, 266, 168, 238, 168, 238, 168, 238], [196, 196, 126, 336, 1960, 0, 910, 140, 238, 308, 238, 308, 238, 308], [196, 196, 126, 336, 0, 1960, 910, 140, 238, 308, 238, 308, 238, 308], [336, 336, 266, 476, 140, 140, 1050, 280, 378, 448, 378, 448, 378, 448], [126, 126, 56, 266, 910, 910, 840, 1050, 168, 238, 168, 238, 168, 238], [308, 308, 238, 448, 308, 308, 238, 448, 1358, 168, 238, 448, 238, 448], [238, 238, 168, 378, 238, 238, 168, 378, 168, 1358, 728, 238, 728, 238], [308, 308, 238, 448, 308, 308, 238, 448, 238, 448, 1358, 168, 238, 448], [238, 238, 168, 378, 238, 238, 168, 378, 728, 238, 168, 1358, 728, 238], [308, 308, 238, 448, 308, 308, 238, 448, 238, 448, 238, 448, 1358, 168], [238, 238, 168, 378, 238, 238, 168, 378, 728, 238, 728, 238, 168, 1358]]⟩
theorem row016_inv : checkMatrix row016 row016_w = true := by decide +kernel
def row017_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 4, 3, 3, 4, 4], 5376, 1843, [[10752, 0, 5040, 672, 2768, 848, 2608, 1168, 1824, 816, 1456, 1552, 1152, 1152, 1528, 1528], [0, 10752, 5040, 672, 2768, 848, 2608, 1168, 1824, 816, 1456, 1552, 1152, 1152, 1528, 1528], [672, 672, 5712, 1344, 3440, 1520, 3280, 1840, 2496, 1488, 2128, 2224, 1824, 1824, 2200, 2200], [5040, 5040, 4704, 5712, 2432, 512, 2272, 832, 1488, 480, 1120, 1216, 816, 816, 1192, 1192], [848, 848, 512, 1520, 6432, 1440, 640, 2272, 3440, 2432, 4096, 1120, 2768, 2768, 1864, 1864], [2768, 2768, 2432, 3440, 1440, 6432, 4096, 1120, 1520, 512, 640, 2272, 848, 848, 1864, 1864], [1168, 1168, 832, 1840, 1120, 2272, 6592, 2080, 2224, 1216, 832, 4000, 1552, 1552, 3208, 3208], [2608, 2608, 2272, 3280, 4096, 640, 1120, 6592, 2128, 1120, 2272, 832, 1456, 1456, 1192, 1192], [816, 816, 480, 1488, 512, 2432, 1120, 1216, 5712, 4704, 2272, 832, 5040, 5040, 1192, 1192], [1824, 1824, 1488, 2496, 1520, 3440, 2128, 2224, 1344, 5712, 3280, 1840, 672, 672, 2200, 2200], [1552, 1552, 1216, 2224, 2272, 1120, 832, 4000, 1840, 832, 6592, 2080, 1168, 1168, 3208, 3208], [1456, 1456, 1120, 2128, 640, 4096, 2272, 832, 3280, 2272, 1120, 6592, 2608, 2608, 1192, 1192], [1152, 1152, 816, 1824, 848, 2768, 1456, 1552, 672, 5040, 2608, 1168, 10752, 0, 1528, 1528], [1152, 1152, 816, 1824, 848, 2768, 1456, 1552, 672, 5040, 2608, 1168, 0, 10752, 1528, 1528], [1528, 1528, 1192, 2200, 1864, 1864, 1192, 3208, 2200, 1192, 1192, 3208, 1528, 1528, 8752, 688], [1528, 1528, 1192, 2200, 1864, 1864, 1192, 3208, 2200, 1192, 1192, 3208, 1528, 1528, 688, 8752]]⟩
theorem row017_inv : checkMatrix row017 row017_w = true := by decide +kernel
def row018_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 5, 5, 5], 252, 83, [[504, 0, 238, 28, 124, 46, 128, 38, 78, 60, 78, 60, 70, 64, 82, 40, 54, 54], [0, 504, 238, 28, 124, 46, 128, 38, 78, 60, 78, 60, 70, 64, 82, 40, 54, 54], [28, 28, 266, 56, 152, 74, 156, 66, 106, 88, 106, 88, 98, 92, 110, 68, 82, 82], [238, 238, 224, 266, 110, 32, 114, 24, 64, 46, 64, 46, 56, 50, 68, 26, 40, 40], [46, 46, 32, 74, 302, 80, 42, 96, 184, 94, 184, 94, 32, 170, 92, 50, 64, 64], [124, 124, 110, 152, 56, 302, 192, 30, 46, 64, 46, 64, 110, 32, 98, 56, 70, 70], [38, 38, 24, 66, 30, 96, 298, 64, 56, 110, 56, 110, 192, 42, 156, 114, 128, 128], [128, 128, 114, 156, 192, 42, 64, 298, 110, 56, 110, 56, 30, 96, 66, 24, 38, 38], [60, 60, 46, 88, 64, 94, 56, 110, 366, 24, 30, 192, 46, 184, 106, 64, 78, 78], [78, 78, 64, 106, 46, 184, 110, 56, 24, 366, 192, 30, 64, 94, 88, 46, 60, 60], [60, 60, 46, 88, 64, 94, 56, 110, 30, 192, 366, 24, 46, 184, 106, 64, 78, 78], [78, 78, 64, 106, 46, 184, 110, 56, 192, 30, 24, 366, 64, 94, 88, 46, 60, 60], [64, 64, 50, 92, 32, 170, 96, 42, 94, 184, 94, 184, 302, 80, 74, 32, 46, 46], [70, 70, 56, 98, 110, 32, 30, 192, 64, 46, 64, 46, 56, 302, 152, 110, 124, 124], [40, 40, 26, 68, 56, 50, 24, 114, 46, 64, 46, 64, 110, 32, 266, 224, 238, 238], [82, 82, 68, 110, 98, 92, 66, 156, 88, 106, 88, 106, 152, 74, 56, 266, 28, 28], [54, 54, 40, 82, 70, 64, 38, 128, 60, 78, 60, 78, 124, 46, 28, 238, 504, 0], [54, 54, 40, 82, 70, 64, 38, 128, 60, 78, 60, 78, 124, 46, 28, 238, 0, 504]]⟩
theorem row018_inv : checkMatrix row018 row018_w = true := by decide +kernel
def row019_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 4, 4, 4], 960, 325, [[1920, 0, 900, 120, 440, 260, 520, 100, 320, 320, 280, 160, 280, 160, 190, 190], [0, 1920, 900, 120, 440, 260, 520, 100, 320, 320, 280, 160, 280, 160, 190, 190], [120, 120, 1020, 240, 560, 380, 640, 220, 440, 440, 400, 280, 400, 280, 310, 310], [900, 900, 840, 1020, 380, 200, 460, 40, 260, 260, 220, 100, 220, 100, 130, 130], [260, 260, 200, 380, 1020, 840, 460, 40, 900, 900, 220, 100, 220, 100, 130, 130], [440, 440, 380, 560, 240, 1020, 640, 220, 120, 120, 400, 280, 400, 280, 310, 310], [100, 100, 40, 220, 220, 40, 940, 520, 100, 100, 700, 580, 700, 580, 610, 610], [520, 520, 460, 640, 640, 460, 400, 940, 520, 520, 160, 40, 160, 40, 70, 70], [320, 320, 260, 440, 120, 900, 520, 100, 1920, 0, 280, 160, 280, 160, 190, 190], [320, 320, 260, 440, 120, 900, 520, 100, 0, 1920, 280, 160, 280, 160, 190, 190], [160, 160, 100, 280, 280, 100, 40, 580, 160, 160, 1336, 448, 184, 832, 670, 670], [280, 280, 220, 400, 400, 220, 160, 700, 280, 280, 112, 1336, 688, 184, 310, 310], [160, 160, 100, 280, 280, 100, 40, 580, 160, 160, 184, 832, 1336, 448, 670, 670], [280, 280, 220, 400, 400, 220, 160, 700, 280, 280, 688, 184, 112, 1336, 310, 310], [190, 190, 130, 310, 310, 130, 70, 610, 190, 190, 310, 670, 310, 670, 1660, 220], [190, 190, 130, 310, 310, 130, 70, 610, 190, 190, 310, 670, 310, 670, 220, 1660]]⟩
theorem row019_inv : checkMatrix row019 row019_w = true := by decide +kernel
def row020_w : Witness := ⟨[0, 0, 0, 2, 1, 1, 1, 2, 2, 3, 2, 3, 3, 3], 784, 274, [[1568, 0, 728, 112, 196, 196, 140, 308, 294, 182, 294, 182, 210, 210], [0, 1568, 728, 112, 196, 196, 140, 308, 294, 182, 294, 182, 210, 210], [112, 112, 840, 224, 308, 308, 252, 420, 406, 294, 406, 294, 322, 322], [728, 728, 672, 840, 140, 140, 84, 252, 238, 126, 238, 126, 154, 154], [196, 196, 140, 308, 1568, 0, 728, 112, 294, 182, 294, 182, 210, 210], [196, 196, 140, 308, 0, 1568, 728, 112, 294, 182, 294, 182, 210, 210], [308, 308, 252, 420, 112, 112, 840, 224, 406, 294, 406, 294, 322, 322], [140, 140, 84, 252, 728, 728, 672, 840, 238, 126, 238, 126, 154, 154], [182, 182, 126, 294, 182, 182, 126, 294, 1015, 315, 133, 609, 490, 490], [294, 294, 238, 406, 294, 294, 238, 406, 147, 1015, 441, 133, 210, 210], [182, 182, 126, 294, 182, 182, 126, 294, 133, 609, 1015, 315, 490, 490], [294, 294, 238, 406, 294, 294, 238, 406, 441, 133, 147, 1015, 210, 210], [210, 210, 154, 322, 210, 210, 154, 322, 210, 490, 210, 490, 1302, 126], [210, 210, 154, 322, 210, 210, 154, 322, 210, 490, 210, 490, 126, 1302]]⟩
theorem row020_inv : checkMatrix row020 row020_w = true := by decide +kernel
def row021_w : Witness := ⟨[0, 0, 0, 4, 1, 1, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4], 192, 63, [[384, 0, 180, 24, 48, 48, 36, 72, 48, 48, 48, 48, 36, 72, 36, 72], [0, 384, 180, 24, 48, 48, 36, 72, 48, 48, 48, 48, 36, 72, 36, 72], [24, 24, 204, 48, 72, 72, 60, 96, 72, 72, 72, 72, 60, 96, 60, 96], [180, 180, 168, 204, 36, 36, 24, 60, 36, 36, 36, 36, 24, 60, 24, 60], [48, 48, 36, 72, 384, 0, 180, 24, 48, 48, 48, 48, 36, 72, 36, 72], [48, 48, 36, 72, 0, 384, 180, 24, 48, 48, 48, 48, 36, 72, 36, 72], [72, 72, 60, 96, 24, 24, 204, 48, 72, 72, 72, 72, 60, 96, 60, 96], [36, 36, 24, 60, 180, 180, 168, 204, 36, 36, 36, 36, 24, 60, 24, 60], [48, 48, 36, 72, 48, 48, 36, 72, 284, 20, 28, 148, 72, 60, 144, 36], [48, 48, 36, 72, 48, 48, 36, 72, 20, 284, 148, 28, 144, 36, 72, 60], [48, 48, 36, 72, 48, 48, 36, 72, 28, 148, 284, 20, 72, 60, 144, 36], [48, 48, 36, 72, 48, 48, 36, 72, 148, 28, 20, 284, 144, 36, 72, 60], [72, 72, 60, 96, 72, 72, 60, 96, 36, 60, 36, 60, 240, 36, 24, 108], [36, 36, 24, 60, 36, 36, 24, 60, 144, 72, 144, 72, 60, 240, 132, 24], [72, 72, 60, 96, 72, 72, 60, 96, 60, 36, 60, 36, 24, 108, 240, 36], [36, 36, 24, 60, 36, 36, 24, 60, 72, 144, 72, 144, 132, 24, 60, 240]]⟩
theorem row021_inv : checkMatrix row021 row021_w = true := by decide +kernel
def row022_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 3, 3, 3], 2940, 1075, [[5880, 0, 2730, 420, 1400, 770, 1540, 490, 980, 980, 700, 700, 700, 700], [0, 5880, 2730, 420, 1400, 770, 1540, 490, 980, 980, 700, 700, 700, 700], [420, 420, 3150, 840, 1820, 1190, 1960, 910, 1400, 1400, 1120, 1120, 1120, 1120], [2730, 2730, 2520, 3150, 1190, 560, 1330, 280, 770, 770, 490, 490, 490, 490], [770, 770, 560, 1190, 3150, 2520, 1330, 280, 2730, 2730, 490, 490, 490, 490], [1400, 1400, 1190, 1820, 840, 3150, 1960, 910, 420, 420, 1120, 1120, 1120, 1120], [490, 490, 280, 910, 910, 280, 3010, 1960, 490, 490, 2170, 2170, 2170, 2170], [1540, 1540, 1330, 1960, 1960, 1330, 1120, 3010, 1540, 1540, 280, 280, 280, 280], [980, 980, 770, 1400, 420, 2730, 1540, 490, 5880, 0, 700, 700, 700, 700], [980, 980, 770, 1400, 420, 2730, 1540, 490, 0, 5880, 700, 700, 700, 700], [700, 700, 490, 1120, 1120, 490, 280, 2170, 700, 700, 4928, 1008, 1792, 1792], [700, 700, 490, 1120, 1120, 490, 280, 2170, 700, 700, 1008, 4928, 1792, 1792], [700, 700, 490, 1120, 1120, 490, 280, 2170, 700, 700, 1792, 1792, 4928, 1008], [700, 700, 490, 1120, 1120, 490, 280, 2170, 700, 700, 1792, 1792, 1008, 4928]]⟩
theorem row022_inv : checkMatrix row022 row022_w = true := by decide +kernel
end Kemeny.Bounds
end InvPart1Source
noncomputable section SmallPart1Source
namespace Kemeny.Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem row001_small : (shortMax row001 && shortMin row001) = true := by decide +kernel
theorem row002_small : (shortMax row002 && shortMin row002) = true := by decide +kernel
theorem row003_small : (shortMax row003 && shortMin row003) = true := by decide +kernel
theorem row004_small : (shortMax row004 && shortMin row004) = true := by decide +kernel
theorem row005_small : (shortMax row005 && shortMin row005) = true := by decide +kernel
theorem row006_small : (shortMax row006 && shortMin row006) = true := by decide +kernel
theorem row007_small : (shortMax row007 && shortMin row007) = true := by decide +kernel
theorem row008_small : (shortMax row008 && shortMin row008) = true := by decide +kernel
theorem row009_small : (shortMax row009 && shortMin row009) = true := by decide +kernel
theorem row010_small : (shortMax row010 && shortMin row010) = true := by decide +kernel
theorem row011_small : (shortMax row011 && shortMin row011) = true := by decide +kernel
theorem row012_small : (shortMax row012 && shortMin row012) = true := by decide +kernel
theorem row013_small : (shortMax row013 && shortMin row013) = true := by decide +kernel
theorem row014_small : (shortMax row014 && shortMin row014) = true := by decide +kernel
theorem row015_small : (shortMax row015 && shortMin row015) = true := by decide +kernel
theorem row016_small : (shortMax row016 && shortMin row016) = true := by decide +kernel
theorem row017_small : (shortMax row017 && shortMin row017) = true := by decide +kernel
theorem row018_small : (shortMax row018 && shortMin row018) = true := by decide +kernel
theorem row019_small : (shortMax row019 && shortMin row019) = true := by decide +kernel
theorem row020_small : (shortMax row020 && shortMin row020) = true := by decide +kernel
theorem row021_small : (shortMax row021 && shortMin row021) = true := by decide +kernel
theorem row022_small : (shortMax row022 && shortMin row022) = true := by decide +kernel
end Kemeny.Bounds
end SmallPart1Source
noncomputable section BoundPart2Source
namespace Kemeny.Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def row023 : Row := ⟨1000112132234354545, [3, 1, 1, 1, 3, 1, 1, 1, 2], [[75, 60, 70, 70, 100, 88, 88, 96, 96], [60, 30, 40, 40, 70, 58, 58, 66, 66], [70, 40, 30, 40, 60, 58, 58, 66, 66], [70, 40, 40, 30, 70, 48, 48, 56, 56], [100, 70, 60, 70, 75, 88, 88, 96, 96], [88, 58, 58, 48, 88, 48, 54, 59, 59], [88, 58, 58, 48, 88, 54, 48, 59, 59], [96, 66, 66, 56, 96, 59, 59, 57, 62], [96, 66, 66, 56, 96, 59, 59, 62, 57]], 15, [73, 0, 0, 0, 73, 0, 0, 17, 17], 16039, 29790⟩
theorem row023_ok : check row023 = true := by decide +kernel
def row024 : Row := ⟨10001121422343434, [3, 1, 1, 1, 3, 1, 2, 2], [[75, 60, 70, 70, 100, 94, 94, 94], [60, 30, 40, 40, 70, 64, 64, 64], [70, 40, 30, 40, 60, 64, 64, 64], [70, 40, 40, 30, 70, 54, 54, 54], [100, 70, 60, 70, 75, 94, 94, 94], [94, 64, 64, 54, 94, 54, 60, 60], [94, 64, 64, 54, 94, 60, 54, 60], [94, 64, 64, 54, 94, 60, 60, 54]], 15, [108, 0, 0, 0, 108, 13, 13, 13], 22566, 34800⟩
theorem row024_ok : check row024 = true := by decide +kernel
def row025 : Row := ⟨100021213132233, [3, 1, 1, 1, 2, 3, 3], [[100, 80, 100, 124, 124, 115, 140], [80, 40, 60, 84, 84, 75, 100], [100, 60, 40, 64, 64, 75, 80], [124, 84, 64, 64, 72, 99, 84], [124, 84, 64, 72, 64, 99, 84], [115, 75, 75, 99, 99, 80, 115], [140, 100, 80, 84, 84, 115, 80]], 20, [3, 0, 0, 0, 0, 0, 2], 580, 790⟩
theorem row025_ok : check row025 = true := by decide +kernel
def row026 : Row := ⟨10001121223343444, [3, 1, 1, 2, 1, 1, 2, 3], [[150, 120, 160, 160, 150, 186, 186, 210], [120, 60, 100, 100, 90, 126, 126, 150], [160, 100, 105, 115, 100, 136, 136, 160], [160, 100, 115, 105, 100, 136, 136, 160], [150, 90, 100, 100, 60, 96, 96, 120], [186, 126, 136, 136, 96, 96, 108, 126], [186, 126, 136, 136, 96, 108, 96, 126], [210, 150, 160, 160, 120, 126, 126, 120]], 30, [3, 0, 0, 0, 0, 0, 0, 2], 870, 1560⟩
theorem row026_ok : check row026 = true := by decide +kernel
def row027 : Row := ⟨1000111122222, [3, 1, 3, 1, 3, 3], [[300, 240, 345, 300, 404, 404], [240, 120, 225, 180, 284, 284], [345, 225, 240, 225, 329, 329], [300, 180, 225, 120, 224, 224], [404, 284, 329, 224, 220, 256], [404, 284, 329, 224, 256, 220]], 60, [83, 0, 0, 0, 26, 26], 45908, 42150⟩
theorem row027_ok : check row027 = true := by decide +kernel
def row028 : Row := ⟨10004121213233444, [3, 1, 1, 2, 1, 1, 1, 3], [[300, 240, 404, 404, 372, 372, 300, 345], [240, 120, 284, 284, 252, 252, 180, 225], [404, 284, 228, 248, 236, 236, 224, 329], [404, 284, 248, 228, 236, 236, 224, 329], [372, 252, 236, 236, 192, 216, 192, 297], [372, 252, 236, 236, 216, 192, 192, 297], [300, 180, 224, 224, 192, 192, 120, 225], [345, 225, 329, 329, 297, 297, 225, 240]], 60, [83, 0, 26, 26, 0, 0, 0, 0], 45908, 53190⟩
theorem row028_ok : check row028 = true := by decide +kernel
def row029 : Row := ⟨100011212233333, [3, 1, 1, 2, 1, 3, 3], [[150, 120, 160, 160, 150, 202, 202], [120, 60, 100, 100, 90, 142, 142], [160, 100, 105, 115, 100, 152, 152], [160, 100, 115, 105, 100, 152, 152], [150, 90, 100, 100, 60, 112, 112], [202, 142, 152, 152, 112, 110, 128], [202, 142, 152, 152, 112, 128, 110]], 30, [83, 0, 0, 0, 0, 26, 26], 22954, 31200⟩
theorem row029_ok : check row029 = true := by decide +kernel
def row030 : Row := ⟨1000112122334354545, [3, 1, 1, 2, 1, 1, 1, 1, 2], [[150, 120, 160, 160, 150, 186, 186, 202, 202], [120, 60, 100, 100, 90, 126, 126, 142, 142], [160, 100, 105, 115, 100, 136, 136, 152, 152], [160, 100, 115, 105, 100, 136, 136, 152, 152], [150, 90, 100, 100, 60, 96, 96, 112, 112], [186, 126, 136, 136, 96, 96, 108, 118, 118], [186, 126, 136, 136, 96, 108, 96, 118, 118], [202, 142, 152, 152, 112, 118, 118, 114, 124], [202, 142, 152, 152, 112, 118, 118, 124, 114]], 30, [83, 0, 0, 0, 0, 0, 0, 26, 26], 22954, 36720⟩
theorem row030_ok : check row030 = true := by decide +kernel
def row031 : Row := ⟨100021313132223, [3, 1, 1, 2, 2, 3, 1], [[100, 80, 132, 132, 132, 115, 100], [80, 40, 92, 92, 92, 75, 60], [132, 92, 72, 80, 80, 107, 72], [132, 92, 80, 72, 80, 107, 72], [132, 92, 80, 80, 72, 107, 72], [115, 75, 107, 107, 107, 80, 75], [100, 60, 72, 72, 72, 75, 40]], 20, [257, 0, 50, 50, 50, 3, 0], 45845, 40760⟩
theorem row031_ok : check row031 = true := by decide +kernel
def row032 : Row := ⟨10001121224343434, [3, 1, 1, 2, 1, 1, 2, 2], [[150, 120, 160, 160, 150, 198, 198, 198], [120, 60, 100, 100, 90, 138, 138, 138], [160, 100, 105, 115, 100, 148, 148, 148], [160, 100, 115, 105, 100, 148, 148, 148], [150, 90, 100, 100, 60, 108, 108, 108], [198, 138, 148, 148, 108, 108, 120, 120], [198, 138, 148, 148, 108, 120, 108, 120], [198, 138, 148, 148, 108, 120, 120, 108]], 30, [41, 0, 0, 0, 0, 8, 8, 8], 10902, 14400⟩
theorem row032_ok : check row032 = true := by decide +kernel
def row033 : Row := ⟨100011212232333, [3, 1, 1, 2, 1, 2, 3], [[200, 160, 208, 208, 225, 225, 260], [160, 80, 128, 128, 145, 145, 180], [208, 128, 128, 144, 153, 153, 188], [208, 128, 144, 128, 153, 153, 188], [225, 145, 153, 153, 120, 140, 165], [225, 145, 153, 153, 140, 120, 165], [260, 180, 188, 188, 165, 165, 160]], 40, [5, 0, 0, 0, 0, 0, 3], 1780, 2896⟩
theorem row033_ok : check row033 = true := by decide +kernel
def row034 : Row := ⟨1000211121222, [3, 1, 3, 1, 2, 3], [[825, 660, 1056, 906, 906, 946], [660, 330, 726, 576, 576, 616], [1056, 726, 660, 675, 675, 814], [906, 576, 675, 480, 570, 664], [906, 576, 675, 570, 480, 664], [946, 616, 814, 664, 664, 605]], 165, [12, 0, 7, 0, 0, 0], 17292, 20202⟩
theorem row034_ok : check row034 = true := by decide +kernel
def row035 : Row := ⟨100011213222333, [3, 1, 1, 1, 3, 1, 3], [[160, 128, 160, 160, 197, 172, 197], [128, 64, 96, 96, 133, 108, 133], [160, 96, 88, 104, 129, 108, 137], [160, 96, 104, 88, 137, 108, 129], [197, 133, 129, 137, 128, 129, 164], [172, 108, 108, 108, 129, 88, 129], [197, 133, 137, 129, 164, 129, 128]], 32, [102, 0, 0, 0, 37, 0, 37], 30898, 42560⟩
theorem row035_ok : check row035 = true := by decide +kernel
def row036 : Row := ⟨10001121323243444, [3, 1, 1, 1, 1, 1, 1, 3], [[285, 228, 294, 294, 316, 310, 310, 361], [228, 114, 180, 180, 202, 196, 196, 247], [294, 180, 177, 201, 211, 202, 208, 256], [294, 180, 201, 177, 211, 208, 202, 256], [316, 202, 211, 211, 195, 208, 208, 259], [310, 196, 202, 208, 208, 168, 198, 234], [310, 196, 208, 202, 208, 198, 168, 234], [361, 247, 256, 256, 259, 234, 234, 228]], 57, [7, 0, 0, 0, 0, 0, 0, 4], 3439, 4852⟩
theorem row036_ok : check row036 = true := by decide +kernel
def row037 : Row := ⟨100021212132333, [3, 1, 1, 2, 1, 1, 3], [[900, 720, 996, 996, 980, 960, 1135], [720, 360, 636, 636, 620, 600, 775], [996, 636, 616, 688, 656, 676, 831], [996, 636, 688, 616, 656, 676, 831], [980, 620, 656, 656, 520, 620, 735], [960, 600, 676, 676, 620, 520, 735], [1135, 775, 831, 831, 735, 735, 720]], 180, [83, 0, 0, 0, 0, 0, 47], 128045, 153600⟩
theorem row037_ok : check row037 = true := by decide +kernel
def row038 : Row := ⟨10001141423232434, [3, 1, 1, 2, 1, 2, 1, 1], [[600, 480, 624, 624, 745, 745, 675, 675], [480, 240, 384, 384, 505, 505, 435, 435], [624, 384, 384, 432, 529, 529, 459, 459], [624, 384, 432, 384, 529, 529, 459, 459], [745, 505, 529, 529, 450, 490, 460, 460], [745, 505, 529, 529, 490, 450, 460, 460], [675, 435, 459, 459, 460, 460, 360, 420], [675, 435, 459, 459, 460, 460, 420, 360]], 120, [110, 0, 0, 0, 29, 29, 0, 0], 109210, 146688⟩
theorem row038_ok : check row038 = true := by decide +kernel
def row039 : Row := ⟨10001121423233444, [3, 1, 1, 1, 1, 2, 1, 3], [[480, 384, 480, 480, 560, 560, 516, 591], [384, 192, 288, 288, 368, 368, 324, 399], [480, 288, 264, 312, 356, 356, 324, 411], [480, 288, 312, 264, 380, 380, 324, 387], [560, 368, 356, 380, 354, 386, 356, 461], [560, 368, 356, 380, 386, 354, 356, 461], [516, 324, 324, 324, 356, 356, 264, 387], [591, 399, 411, 387, 461, 461, 387, 384]], 96, [1764, 0, 0, 0, 71, 71, 0, 878], 1445138, 1802880⟩
theorem row039_ok : check row039 = true := by decide +kernel
def row040 : Row := ⟨100031212132333, [3, 1, 1, 2, 1, 1, 3], [[825, 660, 1006, 1006, 906, 906, 946], [660, 330, 676, 676, 576, 576, 616], [1006, 676, 615, 670, 625, 625, 764], [1006, 676, 670, 615, 625, 625, 764], [906, 576, 625, 625, 480, 570, 664], [906, 576, 625, 625, 570, 480, 664], [946, 616, 764, 764, 664, 664, 605]], 165, [4843, 0, 1203, 1203, 0, 0, 11], 6426317, 5303430⟩
theorem row040_ok : check row040 = true := by decide +kernel
def row041 : Row := ⟨1000112132324354545, [3, 1, 1, 1, 1, 1, 1, 1, 2], [[285, 228, 294, 294, 316, 310, 310, 344, 344], [228, 114, 180, 180, 202, 196, 196, 230, 230], [294, 180, 177, 201, 211, 202, 208, 239, 239], [294, 180, 201, 177, 211, 208, 202, 239, 239], [316, 202, 211, 211, 195, 208, 208, 242, 242], [310, 196, 202, 208, 208, 168, 198, 217, 217], [310, 196, 208, 202, 208, 198, 168, 217, 217], [344, 230, 239, 239, 242, 217, 217, 213, 232], [344, 230, 239, 239, 242, 217, 217, 232, 213]], 57, [243, 0, 0, 0, 0, 0, 0, 59, 59], 109847, 140068⟩
theorem row041_ok : check row041 = true := by decide +kernel
def row042 : Row := ⟨10004121213243434, [3, 1, 1, 2, 1, 1, 1, 2], [[450, 360, 540, 540, 490, 480, 498, 498], [360, 180, 360, 360, 310, 300, 318, 318], [540, 360, 335, 365, 340, 340, 388, 388], [540, 360, 365, 335, 340, 340, 388, 388], [490, 310, 340, 340, 260, 310, 328, 328], [480, 300, 340, 340, 310, 260, 338, 338], [498, 318, 388, 388, 328, 338, 308, 344], [498, 318, 388, 388, 328, 338, 344, 308]], 90, [38, 0, 9, 9, 0, 0, 0, 0], 26820, 27872⟩
theorem row042_ok : check row042 = true := by decide +kernel
def row043 : Row := ⟨1000112121222, [3, 1, 1, 2, 2, 3], [[165, 132, 180, 180, 180, 198], [132, 66, 114, 114, 114, 132], [180, 114, 106, 124, 124, 136], [180, 114, 124, 106, 124, 136], [180, 114, 124, 124, 106, 136], [198, 132, 136, 136, 136, 121]], 33, [7, 0, 0, 0, 0, 3], 1749, 1668⟩
theorem row043_ok : check row043 = true := by decide +kernel
def row044 : Row := ⟨100011213232333, [3, 1, 1, 1, 1, 2, 3], [[3255, 2604, 3318, 3318, 3642, 3642, 3892], [2604, 1302, 2016, 2016, 2340, 2340, 2590], [3318, 2016, 1932, 2226, 2361, 2361, 2674], [3318, 2016, 2226, 1932, 2445, 2445, 2632], [3642, 2340, 2361, 2445, 2157, 2436, 2704], [3642, 2340, 2361, 2445, 2436, 2157, 2704], [3892, 2590, 2674, 2632, 2704, 2704, 2387]], 651, [215, 0, 0, 0, 0, 0, 91], 1053997, 1063128⟩
theorem row044_ok : check row044 = true := by decide +kernel
end Kemeny.Bounds
end BoundPart2Source
noncomputable section InvPart2Source
namespace Kemeny.Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def row023_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 5, 4, 5], 180, 55, [[360, 0, 170, 20, 80, 50, 100, 10, 60, 60, 50, 20, 50, 20, 30, 30, 30, 30], [0, 360, 170, 20, 80, 50, 100, 10, 60, 60, 50, 20, 50, 20, 30, 30, 30, 30], [20, 20, 190, 40, 100, 70, 120, 30, 80, 80, 70, 40, 70, 40, 50, 50, 50, 50], [170, 170, 160, 190, 70, 40, 90, 0, 50, 50, 40, 10, 40, 10, 20, 20, 20, 20], [50, 50, 40, 70, 190, 160, 90, 0, 170, 170, 40, 10, 40, 10, 20, 20, 20, 20], [80, 80, 70, 100, 40, 190, 120, 30, 20, 20, 70, 40, 70, 40, 50, 50, 50, 50], [10, 10, 0, 30, 30, 0, 170, 80, 10, 10, 120, 90, 120, 90, 100, 100, 100, 100], [100, 100, 90, 120, 120, 90, 80, 170, 100, 100, 30, 0, 30, 0, 10, 10, 10, 10], [60, 60, 50, 80, 20, 170, 100, 10, 360, 0, 50, 20, 50, 20, 30, 30, 30, 30], [60, 60, 50, 80, 20, 170, 100, 10, 0, 360, 50, 20, 50, 20, 30, 30, 30, 30], [20, 20, 10, 40, 40, 10, 0, 90, 20, 20, 238, 64, 22, 136, 146, 74, 146, 74], [50, 50, 40, 70, 70, 40, 30, 120, 50, 50, 16, 238, 124, 22, 32, 68, 32, 68], [20, 20, 10, 40, 40, 10, 0, 90, 20, 20, 22, 136, 238, 64, 74, 146, 74, 146], [50, 50, 40, 70, 70, 40, 30, 120, 50, 50, 124, 22, 16, 238, 68, 32, 68, 32], [30, 30, 20, 50, 50, 20, 10, 100, 30, 30, 68, 74, 32, 146, 276, 24, 36, 144], [30, 30, 20, 50, 50, 20, 10, 100, 30, 30, 32, 146, 68, 74, 24, 276, 144, 36], [30, 30, 20, 50, 50, 20, 10, 100, 30, 30, 68, 74, 32, 146, 36, 144, 276, 24], [30, 30, 20, 50, 50, 20, 10, 100, 30, 30, 32, 146, 68, 74, 144, 36, 24, 276]]⟩
theorem row023_inv : checkMatrix row023 row023_w = true := by decide +kernel
def row024_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 4, 2, 2, 3, 4, 3, 4, 3, 4], 1920, 635, [[3840, 0, 1800, 240, 880, 520, 1040, 200, 640, 640, 320, 440, 320, 440, 320, 440], [0, 3840, 1800, 240, 880, 520, 1040, 200, 640, 640, 320, 440, 320, 440, 320, 440], [240, 240, 2040, 480, 1120, 760, 1280, 440, 880, 880, 560, 680, 560, 680, 560, 680], [1800, 1800, 1680, 2040, 760, 400, 920, 80, 520, 520, 200, 320, 200, 320, 200, 320], [520, 520, 400, 760, 2040, 1680, 920, 80, 1800, 1800, 200, 320, 200, 320, 200, 320], [880, 880, 760, 1120, 480, 2040, 1280, 440, 240, 240, 560, 680, 560, 680, 560, 680], [200, 200, 80, 440, 440, 80, 1880, 1040, 200, 200, 1160, 1280, 1160, 1280, 1160, 1280], [1040, 1040, 920, 1280, 1280, 920, 800, 1880, 1040, 1040, 80, 200, 80, 200, 80, 200], [640, 640, 520, 880, 240, 1800, 1040, 200, 3840, 0, 320, 440, 320, 440, 320, 440], [640, 640, 520, 880, 240, 1800, 1040, 200, 0, 3840, 320, 440, 320, 440, 320, 440], [440, 440, 320, 680, 680, 320, 200, 1280, 440, 440, 2936, 368, 632, 1136, 632, 1136], [320, 320, 200, 560, 560, 200, 80, 1160, 320, 320, 512, 2936, 1664, 632, 1664, 632], [440, 440, 320, 680, 680, 320, 200, 1280, 440, 440, 632, 1136, 2936, 368, 632, 1136], [320, 320, 200, 560, 560, 200, 80, 1160, 320, 320, 1664, 632, 512, 2936, 1664, 632], [440, 440, 320, 680, 680, 320, 200, 1280, 440, 440, 632, 1136, 632, 1136, 2936, 368], [320, 320, 200, 560, 560, 200, 80, 1160, 320, 320, 1664, 632, 1664, 632, 512, 2936]]⟩
theorem row024_inv : checkMatrix row024 row024_w = true := by decide +kernel
def row025_w : Witness := ⟨[0, 0, 0, 2, 1, 2, 1, 3, 1, 3, 2, 2, 3, 3], 280, 105, [[590, 30, 290, 70, 20, 160, 80, 40, 80, 40, 125, 125, 50, 50], [30, 590, 290, 70, 20, 160, 80, 40, 80, 40, 125, 125, 50, 50], [70, 70, 330, 110, 60, 200, 120, 80, 120, 80, 165, 165, 90, 90], [290, 290, 270, 330, 0, 140, 60, 20, 60, 20, 105, 105, 30, 30], [160, 160, 140, 200, 290, 150, 70, 30, 70, 30, 185, 185, 40, 40], [20, 20, 0, 60, 150, 290, 210, 170, 210, 170, 45, 45, 180, 180], [40, 40, 20, 80, 170, 30, 398, 134, 62, 246, 65, 65, 200, 200], [80, 80, 60, 120, 210, 70, 46, 398, 214, 62, 105, 105, 100, 100], [40, 40, 20, 80, 170, 30, 62, 246, 398, 134, 65, 65, 200, 200], [80, 80, 60, 120, 210, 70, 214, 62, 46, 398, 105, 105, 100, 100], [125, 125, 105, 165, 45, 185, 105, 65, 105, 65, 465, 45, 75, 75], [125, 125, 105, 165, 45, 185, 105, 65, 105, 65, 45, 465, 75, 75], [50, 50, 30, 90, 180, 40, 100, 200, 100, 200, 75, 75, 490, 70], [50, 50, 30, 90, 180, 40, 100, 200, 100, 200, 75, 75, 70, 490]]⟩
theorem row025_inv : checkMatrix row025 row025_w = true := by decide +kernel
def row026_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 4], 3840, 1335, [[7920, 240, 3840, 720, 2160, 960, 2160, 960, 1920, 240, 960, 480, 960, 480, 600, 600], [240, 7920, 3840, 720, 2160, 960, 2160, 960, 1920, 240, 960, 480, 960, 480, 600, 600], [720, 720, 4320, 1200, 2640, 1440, 2640, 1440, 2400, 720, 1440, 960, 1440, 960, 1080, 1080], [3840, 3840, 3600, 4320, 1920, 720, 1920, 720, 1680, 0, 720, 240, 720, 240, 360, 360], [960, 960, 720, 1440, 5440, 400, 320, 2960, 2640, 960, 1680, 1200, 1680, 1200, 1320, 1320], [2160, 2160, 1920, 2640, 880, 5440, 3440, 320, 1920, 240, 960, 480, 960, 480, 600, 600], [960, 960, 720, 1440, 320, 2960, 5440, 400, 2640, 960, 1680, 1200, 1680, 1200, 1320, 1320], [2160, 2160, 1920, 2640, 3440, 320, 880, 5440, 1920, 240, 960, 480, 960, 480, 600, 600], [240, 240, 0, 720, 240, 960, 240, 960, 3840, 2160, 2880, 2400, 2880, 2400, 2520, 2520], [1920, 1920, 1680, 2400, 1920, 2640, 1920, 2640, 1680, 3840, 720, 240, 720, 240, 360, 360], [480, 480, 240, 960, 480, 1200, 480, 1200, 240, 2400, 5424, 1872, 816, 3408, 2760, 2760], [960, 960, 720, 1440, 960, 1680, 960, 1680, 720, 2880, 528, 5424, 2832, 816, 1320, 1320], [480, 480, 240, 960, 480, 1200, 480, 1200, 240, 2400, 816, 3408, 5424, 1872, 2760, 2760], [960, 960, 720, 1440, 960, 1680, 960, 1680, 720, 2880, 2832, 816, 528, 5424, 1320, 1320], [600, 600, 360, 1080, 600, 1320, 600, 1320, 360, 2520, 1320, 2760, 1320, 2760, 6720, 960], [600, 600, 360, 1080, 600, 1320, 600, 1320, 360, 2520, 1320, 2760, 1320, 2760, 960, 6720]]⟩
theorem row026_inv : checkMatrix row026 row026_w = true := by decide +kernel
def row027_w : Witness := ⟨[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2], 1440, 515, [[2940, 60, 1380, 300, 570, 570, 720, 120, 240, 240, 240, 240], [60, 2940, 1380, 300, 570, 570, 720, 120, 240, 240, 240, 240], [300, 300, 1620, 540, 810, 810, 960, 360, 480, 480, 480, 480], [1380, 1380, 1260, 1620, 450, 450, 600, 0, 120, 120, 120, 120], [570, 570, 450, 810, 2340, 180, 870, 270, 390, 390, 390, 390], [570, 570, 450, 810, 180, 2340, 870, 270, 390, 390, 390, 390], [120, 120, 0, 360, 270, 270, 1500, 900, 1020, 1020, 1020, 1020], [720, 720, 600, 960, 870, 870, 660, 1500, 180, 180, 180, 180], [240, 240, 120, 480, 390, 390, 180, 1020, 2388, 468, 852, 852], [240, 240, 120, 480, 390, 390, 180, 1020, 468, 2388, 852, 852], [240, 240, 120, 480, 390, 390, 180, 1020, 852, 852, 2388, 468], [240, 240, 120, 480, 390, 390, 180, 1020, 852, 852, 468, 2388]]⟩
theorem row027_inv : checkMatrix row027 row027_w = true := by decide +kernel
def row028_w : Witness := ⟨[0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 3, 3, 4, 4, 4], 7680, 2865, [[16560, 1200, 8400, 2160, 1440, 1440, 1440, 1440, 960, 2400, 960, 2400, 480, 4800, 3720, 3720], [1200, 16560, 8400, 2160, 1440, 1440, 1440, 1440, 960, 2400, 960, 2400, 480, 4800, 3720, 3720], [2160, 2160, 9360, 3120, 2400, 2400, 2400, 2400, 1920, 3360, 1920, 3360, 1440, 5760, 4680, 4680], [8400, 8400, 7920, 9360, 960, 960, 960, 960, 480, 1920, 480, 1920, 0, 4320, 3240, 3240], [1440, 1440, 960, 2400, 12176, 1424, 1936, 6544, 3504, 3408, 6576, 1872, 4560, 1200, 2040, 2040], [1440, 1440, 960, 2400, 1424, 12176, 6544, 1936, 6576, 1872, 3504, 3408, 4560, 1200, 2040, 2040], [1440, 1440, 960, 2400, 1936, 6544, 12176, 1424, 3504, 3408, 6576, 1872, 4560, 1200, 2040, 2040], [1440, 1440, 960, 2400, 6544, 1936, 1424, 12176, 6576, 1872, 3504, 3408, 4560, 1200, 2040, 2040], [2400, 2400, 1920, 3360, 1872, 3408, 1872, 3408, 10608, 1296, 1392, 5904, 5520, 2160, 3000, 3000], [960, 960, 480, 1920, 6576, 3504, 6576, 3504, 3024, 10608, 6096, 1392, 4080, 720, 1560, 1560], [2400, 2400, 1920, 3360, 3408, 1872, 3408, 1872, 1392, 5904, 10608, 1296, 5520, 2160, 3000, 3000], [960, 960, 480, 1920, 3504, 6576, 3504, 6576, 6096, 1392, 3024, 10608, 4080, 720, 1560, 1560], [4800, 4800, 4320, 5760, 1200, 1200, 1200, 1200, 720, 2160, 720, 2160, 7920, 4560, 5400, 5400], [480, 480, 0, 1440, 4560, 4560, 4560, 4560, 4080, 5520, 4080, 5520, 3600, 7920, 1080, 1080], [3720, 3720, 3240, 4680, 2040, 2040, 2040, 2040, 1560, 3000, 1560, 3000, 1080, 5400, 12960, 1440], [3720, 3720, 3240, 4680, 2040, 2040, 2040, 2040, 1560, 3000, 1560, 3000, 1080, 5400, 1440, 12960]]⟩
theorem row028_inv : checkMatrix row028 row028_w = true := by decide +kernel
def row029_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 3, 3, 3], 1470, 480, [[2940, 0, 1365, 210, 735, 315, 735, 315, 630, 105, 210, 210, 210, 210], [0, 2940, 1365, 210, 735, 315, 735, 315, 630, 105, 210, 210, 210, 210], [210, 210, 1575, 420, 945, 525, 945, 525, 840, 315, 420, 420, 420, 420], [1365, 1365, 1260, 1575, 630, 210, 630, 210, 525, 0, 105, 105, 105, 105], [315, 315, 210, 525, 2030, 140, 70, 1120, 945, 420, 525, 525, 525, 525], [735, 735, 630, 945, 245, 2030, 1225, 70, 630, 105, 210, 210, 210, 210], [315, 315, 210, 525, 70, 1120, 2030, 140, 945, 420, 525, 525, 525, 525], [735, 735, 630, 945, 1225, 70, 245, 2030, 630, 105, 210, 210, 210, 210], [105, 105, 0, 315, 105, 420, 105, 420, 1470, 945, 1050, 1050, 1050, 1050], [630, 630, 525, 840, 630, 945, 630, 945, 525, 1470, 105, 105, 105, 105], [210, 210, 105, 420, 210, 525, 210, 525, 105, 1050, 2429, 469, 861, 861], [210, 210, 105, 420, 210, 525, 210, 525, 105, 1050, 469, 2429, 861, 861], [210, 210, 105, 420, 210, 525, 210, 525, 105, 1050, 861, 861, 2429, 469], [210, 210, 105, 420, 210, 525, 210, 525, 105, 1050, 861, 861, 469, 2429]]⟩
theorem row029_inv : checkMatrix row029 row029_w = true := by decide +kernel
def row030_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 5, 4, 5], 270, 95, [[570, 30, 285, 60, 165, 75, 165, 75, 150, 15, 75, 30, 75, 30, 45, 45, 45, 45], [30, 570, 285, 60, 165, 75, 165, 75, 150, 15, 75, 30, 75, 30, 45, 45, 45, 45], [60, 60, 315, 90, 195, 105, 195, 105, 180, 45, 105, 60, 105, 60, 75, 75, 75, 75], [285, 285, 270, 315, 150, 60, 150, 60, 135, 0, 60, 15, 60, 15, 30, 30, 30, 30], [75, 75, 60, 105, 390, 30, 30, 210, 195, 60, 120, 75, 120, 75, 90, 90, 90, 90], [165, 165, 150, 195, 75, 390, 255, 30, 150, 15, 75, 30, 75, 30, 45, 45, 45, 45], [75, 75, 60, 105, 30, 210, 390, 30, 195, 60, 120, 75, 120, 75, 90, 90, 90, 90], [165, 165, 150, 195, 255, 30, 75, 390, 150, 15, 75, 30, 75, 30, 45, 45, 45, 45], [15, 15, 0, 45, 15, 60, 15, 60, 270, 135, 195, 150, 195, 150, 165, 165, 165, 165], [150, 150, 135, 180, 150, 195, 150, 195, 135, 270, 60, 15, 60, 15, 30, 30, 30, 30], [30, 30, 15, 60, 30, 75, 30, 75, 15, 150, 372, 111, 48, 219, 234, 126, 234, 126], [75, 75, 60, 105, 75, 120, 75, 120, 60, 195, 39, 372, 201, 48, 63, 117, 63, 117], [30, 30, 15, 60, 30, 75, 30, 75, 15, 150, 48, 219, 372, 111, 126, 234, 126, 234], [75, 75, 60, 105, 75, 120, 75, 120, 60, 195, 201, 48, 39, 372, 117, 63, 117, 63], [45, 45, 30, 75, 45, 90, 45, 90, 30, 165, 117, 126, 63, 234, 429, 51, 69, 231], [45, 45, 30, 75, 45, 90, 45, 90, 30, 165, 63, 234, 117, 126, 51, 429, 231, 69], [45, 45, 30, 75, 45, 90, 45, 90, 30, 165, 117, 126, 63, 234, 69, 231, 429, 51], [45, 45, 30, 75, 45, 90, 45, 90, 30, 165, 63, 234, 117, 126, 231, 69, 51, 429]]⟩
theorem row030_inv : checkMatrix row030 row030_w = true := by decide +kernel
def row031_w : Witness := ⟨[0, 0, 0, 2, 1, 3, 1, 3, 1, 3, 2, 2, 2, 3], 1960, 715, [[4130, 210, 2030, 490, 280, 420, 280, 420, 280, 420, 875, 875, 1120, 140], [210, 4130, 2030, 490, 280, 420, 280, 420, 280, 420, 875, 875, 1120, 140], [490, 490, 2310, 770, 560, 700, 560, 700, 560, 700, 1155, 1155, 1400, 420], [2030, 2030, 1890, 2310, 140, 280, 140, 280, 140, 280, 735, 735, 980, 0], [420, 420, 280, 700, 3038, 434, 686, 1218, 686, 1218, 595, 595, 350, 1330], [280, 280, 140, 560, 546, 3038, 1722, 686, 1722, 686, 455, 455, 210, 1190], [420, 420, 280, 700, 686, 1218, 3038, 434, 686, 1218, 595, 595, 350, 1330], [280, 280, 140, 560, 1722, 686, 546, 3038, 1722, 686, 455, 455, 210, 1190], [420, 420, 280, 700, 686, 1218, 686, 1218, 3038, 434, 595, 595, 350, 1330], [280, 280, 140, 560, 1722, 686, 1722, 686, 546, 3038, 455, 455, 210, 1190], [875, 875, 735, 1155, 455, 595, 455, 595, 455, 595, 3255, 315, 1295, 315], [875, 875, 735, 1155, 455, 595, 455, 595, 455, 595, 315, 3255, 1295, 315], [140, 140, 0, 420, 1190, 1330, 1190, 1330, 1190, 1330, 315, 315, 2030, 1050], [1120, 1120, 980, 1400, 210, 350, 210, 350, 210, 350, 1295, 1295, 1050, 2030]]⟩
theorem row031_inv : checkMatrix row031 row031_w = true := by decide +kernel
def row032_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4], 3840, 1305, [[7920, 240, 3840, 720, 2160, 960, 2160, 960, 1920, 240, 480, 720, 480, 720, 480, 720], [240, 7920, 3840, 720, 2160, 960, 2160, 960, 1920, 240, 480, 720, 480, 720, 480, 720], [720, 720, 4320, 1200, 2640, 1440, 2640, 1440, 2400, 720, 960, 1200, 960, 1200, 960, 1200], [3840, 3840, 3600, 4320, 1920, 720, 1920, 720, 1680, 0, 240, 480, 240, 480, 240, 480], [960, 960, 720, 1440, 5440, 400, 320, 2960, 2640, 960, 1200, 1440, 1200, 1440, 1200, 1440], [2160, 2160, 1920, 2640, 880, 5440, 3440, 320, 1920, 240, 480, 720, 480, 720, 480, 720], [960, 960, 720, 1440, 320, 2960, 5440, 400, 2640, 960, 1200, 1440, 1200, 1440, 1200, 1440], [2160, 2160, 1920, 2640, 3440, 320, 880, 5440, 1920, 240, 480, 720, 480, 720, 480, 720], [240, 240, 0, 720, 240, 960, 240, 960, 3840, 2160, 2400, 2640, 2400, 2640, 2400, 2640], [1920, 1920, 1680, 2400, 1920, 2640, 1920, 2640, 1680, 3840, 240, 480, 240, 480, 240, 480], [720, 720, 480, 1200, 720, 1440, 720, 1440, 480, 2640, 5952, 816, 1344, 2352, 1344, 2352], [480, 480, 240, 960, 480, 1200, 480, 1200, 240, 2400, 1104, 5952, 3408, 1344, 3408, 1344], [720, 720, 480, 1200, 720, 1440, 720, 1440, 480, 2640, 1344, 2352, 5952, 816, 1344, 2352], [480, 480, 240, 960, 480, 1200, 480, 1200, 240, 2400, 3408, 1344, 1104, 5952, 3408, 1344], [720, 720, 480, 1200, 720, 1440, 720, 1440, 480, 2640, 1344, 2352, 1344, 2352, 5952, 816], [480, 480, 240, 960, 480, 1200, 480, 1200, 240, 2400, 3408, 1344, 3408, 1344, 1104, 5952]]⟩
theorem row032_inv : checkMatrix row032 row032_w = true := by decide +kernel
def row033_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 3], 3920, 1380, [[7840, 0, 3640, 560, 1960, 840, 1960, 840, 1260, 700, 1260, 700, 840, 840], [0, 7840, 3640, 560, 1960, 840, 1960, 840, 1260, 700, 1260, 700, 840, 840], [560, 560, 4200, 1120, 2520, 1400, 2520, 1400, 1820, 1260, 1820, 1260, 1400, 1400], [3640, 3640, 3360, 4200, 1680, 560, 1680, 560, 980, 420, 980, 420, 560, 560], [840, 840, 560, 1400, 5152, 896, 448, 2464, 2100, 1540, 2100, 1540, 1680, 1680], [1960, 1960, 1680, 2520, 784, 5152, 3136, 448, 1260, 700, 1260, 700, 840, 840], [840, 840, 560, 1400, 448, 2464, 5152, 896, 2100, 1540, 2100, 1540, 1680, 1680], [1960, 1960, 1680, 2520, 3136, 448, 784, 5152, 1260, 700, 1260, 700, 840, 840], [700, 700, 420, 1260, 700, 1540, 700, 1540, 5145, 1645, 735, 3115, 2520, 2520], [1260, 1260, 980, 1820, 1260, 2100, 1260, 2100, 805, 5145, 2275, 735, 1120, 1120], [700, 700, 420, 1260, 700, 1540, 700, 1540, 735, 3115, 5145, 1645, 2520, 2520], [1260, 1260, 980, 1820, 1260, 2100, 1260, 2100, 2275, 735, 805, 5145, 1120, 1120], [840, 840, 560, 1400, 840, 1680, 840, 1680, 1120, 2520, 1120, 2520, 6580, 700], [840, 840, 560, 1400, 840, 1680, 840, 1680, 1120, 2520, 1120, 2520, 700, 6580]]⟩
theorem row033_inv : checkMatrix row033 row033_w = true := by decide +kernel
def row034_w : Witness := ⟨[0, 0, 0, 2, 1, 1, 1, 2, 1, 2, 2, 2], 3960, 1397, [[7920, 0, 3630, 660, 891, 891, 726, 1386, 726, 1386, 1254, 1254], [0, 7920, 3630, 660, 891, 891, 726, 1386, 726, 1386, 1254, 1254], [660, 660, 4290, 1320, 1551, 1551, 1386, 2046, 1386, 2046, 1914, 1914], [3630, 3630, 3300, 4290, 561, 561, 396, 1056, 396, 1056, 924, 924], [891, 891, 561, 1551, 6534, 594, 2409, 1089, 2409, 1089, 1353, 1353], [891, 891, 561, 1551, 594, 6534, 2409, 1089, 2409, 1089, 1353, 1353], [1386, 1386, 1056, 2046, 1089, 1089, 5064, 1044, 744, 2124, 1848, 1848], [726, 726, 396, 1386, 2409, 2409, 1524, 5064, 2964, 744, 1188, 1188], [1386, 1386, 1056, 2046, 1089, 1089, 744, 2124, 5064, 1044, 1848, 1848], [726, 726, 396, 1386, 2409, 2409, 2964, 744, 1524, 5064, 1188, 1188], [1254, 1254, 924, 1914, 1353, 1353, 1188, 1848, 1188, 1848, 5940, 660], [1254, 1254, 924, 1914, 1353, 1353, 1188, 1848, 1188, 1848, 660, 5940]]⟩
theorem row034_inv : checkMatrix row034 row034_w = true := by decide +kernel
def row035_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 2, 3, 3, 3], 3136, 1168, [[6272, 0, 2912, 448, 1568, 672, 1568, 672, 896, 896, 896, 896, 896, 896], [0, 6272, 2912, 448, 1568, 672, 1568, 672, 896, 896, 896, 896, 896, 896], [448, 448, 3360, 896, 2016, 1120, 2016, 1120, 1344, 1344, 1344, 1344, 1344, 1344], [2912, 2912, 2688, 3360, 1344, 448, 1344, 448, 672, 672, 672, 672, 672, 672], [672, 672, 448, 1120, 3808, 1344, 672, 1344, 1960, 1960, 2352, 784, 1176, 1176], [1568, 1568, 1344, 2016, 784, 3808, 2352, 672, 700, 700, 504, 1288, 1092, 1092], [672, 672, 448, 1120, 672, 1344, 3808, 1344, 1176, 1176, 784, 2352, 1960, 1960], [1568, 1568, 1344, 2016, 2352, 672, 784, 3808, 1092, 1092, 1288, 504, 700, 700], [896, 896, 672, 1344, 700, 1960, 1092, 1176, 5173, 469, 1890, 910, 1155, 1155], [896, 896, 672, 1344, 700, 1960, 1092, 1176, 469, 5173, 1890, 910, 1155, 1155], [896, 896, 672, 1344, 1288, 784, 504, 2352, 910, 910, 3948, 1204, 1890, 1890], [896, 896, 672, 1344, 504, 2352, 1288, 784, 1890, 1890, 1204, 3948, 910, 910], [896, 896, 672, 1344, 1092, 1176, 700, 1960, 1155, 1155, 910, 1890, 5173, 469], [896, 896, 672, 1344, 1092, 1176, 700, 1960, 1155, 1155, 910, 1890, 469, 5173]]⟩
theorem row035_inv : checkMatrix row035 row035_w = true := by decide +kernel
def row036_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 4], 3648, 1273, [[7296, 0, 3420, 456, 1824, 684, 1824, 684, 1064, 1064, 1216, 760, 1216, 760, 874, 874], [0, 7296, 3420, 456, 1824, 684, 1824, 684, 1064, 1064, 1216, 760, 1216, 760, 874, 874], [456, 456, 3876, 912, 2280, 1140, 2280, 1140, 1520, 1520, 1672, 1216, 1672, 1216, 1330, 1330], [3420, 3420, 3192, 3876, 1596, 456, 1596, 456, 836, 836, 988, 532, 988, 532, 646, 646], [684, 684, 456, 1140, 4620, 792, 396, 1944, 2708, 788, 2476, 1252, 1324, 1636, 1558, 1558], [1824, 1824, 1596, 2280, 768, 4620, 2880, 396, 584, 1544, 928, 856, 1504, 664, 874, 874], [684, 684, 456, 1140, 396, 1944, 4620, 792, 788, 2708, 1324, 1636, 2476, 1252, 1558, 1558], [1824, 1824, 1596, 2280, 2880, 396, 768, 4620, 1544, 584, 1504, 664, 928, 856, 874, 874], [1064, 1064, 836, 1520, 1544, 788, 584, 2708, 4944, 528, 808, 1504, 2536, 928, 1330, 1330], [1064, 1064, 836, 1520, 584, 2708, 1544, 788, 528, 4944, 2536, 928, 808, 1504, 1330, 1330], [760, 760, 532, 1216, 856, 1252, 664, 1636, 928, 1504, 4600, 1456, 568, 2800, 2242, 2242], [1216, 1216, 988, 1672, 928, 2476, 1504, 1324, 2536, 808, 640, 4600, 1792, 568, 874, 874], [760, 760, 532, 1216, 664, 1636, 856, 1252, 1504, 928, 568, 2800, 4600, 1456, 2242, 2242], [1216, 1216, 988, 1672, 1504, 1324, 928, 2476, 808, 2536, 1792, 568, 640, 4600, 874, 874], [874, 874, 646, 1330, 874, 1558, 874, 1558, 1330, 1330, 874, 2242, 874, 2242, 6004, 532], [874, 874, 646, 1330, 874, 1558, 874, 1558, 1330, 1330, 874, 2242, 874, 2242, 532, 6004]]⟩
theorem row036_inv : checkMatrix row036 row036_w = true := by decide +kernel
def row037_w : Witness := ⟨[0, 0, 0, 2, 1, 2, 1, 2, 1, 3, 2, 3, 3, 3], 2520, 875, [[5040, 0, 2340, 360, 570, 950, 570, 950, 770, 550, 980, 480, 605, 605], [0, 5040, 2340, 360, 570, 950, 570, 950, 770, 550, 980, 480, 605, 605], [360, 360, 2700, 720, 930, 1310, 930, 1310, 1130, 910, 1340, 840, 965, 965], [2340, 2340, 2160, 2700, 390, 770, 390, 770, 590, 370, 800, 300, 425, 425], [950, 950, 770, 1310, 3452, 416, 428, 1424, 740, 800, 1370, 590, 785, 785], [570, 570, 390, 930, 384, 3452, 1896, 428, 1760, 700, 710, 1050, 965, 965], [950, 950, 770, 1310, 428, 1424, 3452, 416, 740, 800, 1370, 590, 785, 785], [570, 570, 390, 930, 1896, 428, 384, 3452, 1760, 700, 710, 1050, 965, 965], [550, 550, 370, 910, 700, 800, 700, 800, 3140, 960, 410, 1870, 1505, 1505], [770, 770, 590, 1130, 1760, 740, 1760, 740, 560, 3140, 1190, 410, 605, 605], [480, 480, 300, 840, 1050, 590, 1050, 590, 410, 1870, 3140, 960, 1505, 1505], [980, 980, 800, 1340, 710, 1370, 710, 1370, 1190, 410, 560, 3140, 605, 605], [605, 605, 425, 965, 965, 785, 965, 785, 605, 1505, 605, 1505, 4115, 335], [605, 605, 425, 965, 965, 785, 965, 785, 605, 1505, 605, 1505, 335, 4115]]⟩
theorem row037_inv : checkMatrix row037 row037_w = true := by decide +kernel
def row038_w : Witness := ⟨[0, 0, 0, 1, 1, 4, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4], 3840, 1215, [[7680, 0, 3600, 480, 1920, 720, 1920, 720, 720, 720, 720, 720, 480, 1200, 480, 1200], [0, 7680, 3600, 480, 1920, 720, 1920, 720, 720, 720, 720, 720, 480, 1200, 480, 1200], [480, 480, 4080, 960, 2400, 1200, 2400, 1200, 1200, 1200, 1200, 1200, 960, 1680, 960, 1680], [3600, 3600, 3360, 4080, 1680, 480, 1680, 480, 480, 480, 480, 480, 240, 960, 240, 960], [720, 720, 480, 1200, 4944, 672, 336, 2208, 1440, 1440, 1440, 1440, 1200, 1920, 1200, 1920], [1920, 1920, 1680, 2400, 768, 4944, 3072, 336, 720, 720, 720, 720, 480, 1200, 480, 1200], [720, 720, 480, 1200, 336, 2208, 4944, 672, 1440, 1440, 1440, 1440, 1200, 1920, 1200, 1920], [1920, 1920, 1680, 2400, 3072, 336, 768, 4944, 720, 720, 720, 720, 480, 1200, 480, 1200], [720, 720, 480, 1200, 720, 1440, 720, 1440, 5680, 400, 560, 2960, 1440, 1200, 2880, 720], [720, 720, 480, 1200, 720, 1440, 720, 1440, 400, 5680, 2960, 560, 2880, 720, 1440, 1200], [720, 720, 480, 1200, 720, 1440, 720, 1440, 560, 2960, 5680, 400, 1440, 1200, 2880, 720], [720, 720, 480, 1200, 720, 1440, 720, 1440, 2960, 560, 400, 5680, 2880, 720, 1440, 1200], [1200, 1200, 960, 1680, 1200, 1920, 1200, 1920, 720, 1200, 720, 1200, 4800, 720, 480, 2160], [480, 480, 240, 960, 480, 1200, 480, 1200, 2880, 1440, 2880, 1440, 1200, 4800, 2640, 480], [1200, 1200, 960, 1680, 1200, 1920, 1200, 1920, 1200, 720, 1200, 720, 480, 2160, 4800, 720], [480, 480, 240, 960, 480, 1200, 480, 1200, 1440, 2880, 1440, 2880, 2640, 480, 1200, 4800]]⟩
theorem row038_inv : checkMatrix row038 row038_w = true := by decide +kernel
def row039_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 3, 3, 4, 4, 4], 12288, 4305, [[24576, 0, 11520, 1536, 6240, 2112, 6048, 2496, 3792, 2880, 3792, 2880, 3024, 3504, 3384, 3384], [0, 24576, 11520, 1536, 6240, 2112, 6048, 2496, 3792, 2880, 3792, 2880, 3024, 3504, 3384, 3384], [1536, 1536, 13056, 3072, 7776, 3648, 7584, 4032, 5328, 4416, 5328, 4416, 4560, 5040, 4920, 4920], [11520, 11520, 10752, 13056, 5472, 1344, 5280, 1728, 3024, 2112, 3024, 2112, 2256, 2736, 2616, 2616], [2112, 2112, 1344, 3648, 14496, 4224, 2016, 4608, 8976, 4992, 8976, 4992, 8208, 2544, 3960, 3960], [6240, 6240, 5472, 7776, 3264, 14496, 9216, 2592, 2352, 2976, 2352, 2976, 1584, 5136, 4248, 4248], [2496, 2496, 1728, 4032, 2592, 4608, 14688, 4992, 3216, 5376, 3216, 5376, 2448, 9072, 7416, 7416], [6048, 6048, 5280, 7584, 9216, 2016, 2880, 14688, 5232, 2784, 5232, 2784, 4464, 1872, 2520, 2520], [2880, 2880, 2112, 4416, 2976, 4992, 2784, 5376, 17936, 1664, 1552, 9856, 8976, 3312, 4728, 4728], [3792, 3792, 3024, 5328, 2352, 8976, 5232, 3216, 1184, 17936, 9376, 1552, 4512, 3456, 3720, 3720], [2880, 2880, 2112, 4416, 2976, 4992, 2784, 5376, 1552, 9856, 17936, 1664, 8976, 3312, 4728, 4728], [3792, 3792, 3024, 5328, 2352, 8976, 5232, 3216, 9376, 1552, 1184, 17936, 4512, 3456, 3720, 3720], [3504, 3504, 2736, 5040, 5136, 2544, 1872, 9072, 3456, 3312, 3456, 3312, 14976, 4704, 7272, 7272], [3024, 3024, 2256, 4560, 1584, 8208, 4464, 2448, 4512, 8976, 4512, 8976, 3744, 14976, 2952, 2952], [3384, 3384, 2616, 4920, 4248, 3960, 2520, 7416, 3720, 4728, 3720, 4728, 2952, 7272, 20016, 1584], [3384, 3384, 2616, 4920, 4248, 3960, 2520, 7416, 3720, 4728, 3720, 4728, 2952, 7272, 1584, 20016]]⟩
theorem row039_inv : checkMatrix row039 row039_w = true := by decide +kernel
def row040_w : Witness := ⟨[0, 0, 0, 3, 1, 2, 1, 2, 1, 3, 2, 3, 3, 3], 32340, 10197, [[64680, 0, 30030, 4620, 6468, 6468, 6468, 6468, 4158, 11088, 4158, 11088, 9702, 9702], [0, 64680, 30030, 4620, 6468, 6468, 6468, 6468, 4158, 11088, 4158, 11088, 9702, 9702], [4620, 4620, 34650, 9240, 11088, 11088, 11088, 11088, 8778, 15708, 8778, 15708, 14322, 14322], [30030, 30030, 27720, 34650, 4158, 4158, 4158, 4158, 1848, 8778, 1848, 8778, 7392, 7392], [6468, 6468, 4158, 11088, 46844, 2744, 3724, 24304, 11214, 9324, 22974, 6384, 9702, 9702], [6468, 6468, 4158, 11088, 2744, 46844, 24304, 3724, 22974, 6384, 11214, 9324, 9702, 9702], [6468, 6468, 4158, 11088, 3724, 24304, 46844, 2744, 11214, 9324, 22974, 6384, 9702, 9702], [6468, 6468, 4158, 11088, 24304, 3724, 2744, 46844, 22974, 6384, 11214, 9324, 9702, 9702], [11088, 11088, 8778, 15708, 6384, 9324, 6384, 9324, 39354, 8064, 4074, 16884, 14322, 14322], [4158, 4158, 1848, 8778, 22974, 11214, 22974, 11214, 8904, 39354, 20664, 4074, 7392, 7392], [11088, 11088, 8778, 15708, 9324, 6384, 9324, 6384, 4074, 16884, 39354, 8064, 14322, 14322], [4158, 4158, 1848, 8778, 11214, 22974, 11214, 22974, 20664, 4074, 8904, 39354, 7392, 7392], [9702, 9702, 7392, 14322, 9702, 9702, 9702, 9702, 7392, 14322, 7392, 14322, 47432, 4312], [9702, 9702, 7392, 14322, 9702, 9702, 9702, 9702, 7392, 14322, 7392, 14322, 4312, 47432]]⟩
theorem row040_inv : checkMatrix row040 row040_w = true := by decide +kernel
def row041_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5], 2052, 665, [[4104, 0, 1938, 228, 1026, 342, 1026, 342, 570, 570, 684, 342, 684, 342, 456, 456, 456, 456], [0, 4104, 1938, 228, 1026, 342, 1026, 342, 570, 570, 684, 342, 684, 342, 456, 456, 456, 456], [228, 228, 2166, 456, 1254, 570, 1254, 570, 798, 798, 912, 570, 912, 570, 684, 684, 684, 684], [1938, 1938, 1824, 2166, 912, 228, 912, 228, 456, 456, 570, 228, 570, 228, 342, 342, 342, 342], [342, 342, 228, 570, 2556, 360, 180, 1008, 1452, 372, 1350, 576, 702, 792, 906, 690, 906, 690], [1026, 1026, 912, 1254, 432, 2556, 1620, 180, 300, 840, 522, 396, 846, 288, 402, 510, 402, 510], [342, 342, 228, 570, 180, 1008, 2556, 360, 372, 1452, 702, 792, 1350, 576, 690, 906, 690, 906], [1026, 1026, 912, 1254, 1620, 180, 432, 2556, 840, 300, 846, 288, 522, 396, 510, 402, 510, 402], [570, 570, 456, 798, 840, 372, 300, 1452, 2724, 240, 426, 732, 1398, 408, 522, 846, 522, 846], [570, 570, 456, 798, 300, 1452, 840, 372, 240, 2724, 1398, 408, 426, 732, 846, 522, 846, 522], [342, 342, 228, 570, 396, 576, 288, 792, 408, 732, 2502, 648, 234, 1404, 1518, 762, 1518, 762], [684, 684, 570, 912, 522, 1350, 846, 702, 1398, 426, 360, 2502, 1008, 234, 348, 564, 348, 564], [342, 342, 228, 570, 288, 792, 396, 576, 732, 408, 234, 1404, 2502, 648, 762, 1518, 762, 1518], [684, 684, 570, 912, 846, 702, 522, 1350, 426, 1398, 1008, 234, 360, 2502, 564, 348, 564, 348], [456, 456, 342, 684, 510, 690, 402, 906, 522, 846, 564, 762, 348, 1518, 3000, 192, 264, 1560], [456, 456, 342, 684, 402, 906, 510, 690, 846, 522, 348, 1518, 564, 762, 192, 3000, 1560, 264], [456, 456, 342, 684, 510, 690, 402, 906, 522, 846, 564, 762, 348, 1518, 264, 1560, 3000, 192], [456, 456, 342, 684, 402, 906, 510, 690, 846, 522, 348, 1518, 564, 762, 1560, 264, 192, 3000]]⟩
theorem row041_inv : checkMatrix row041 row041_w = true := by decide +kernel
def row042_w : Witness := ⟨[0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 4, 3, 4, 3, 4], 11520, 3685, [[23040, 0, 10800, 1440, 2400, 2720, 2400, 2720, 2000, 3520, 1680, 4480, 2400, 4240, 2400, 4240], [0, 23040, 10800, 1440, 2400, 2720, 2400, 2720, 2000, 3520, 1680, 4480, 2400, 4240, 2400, 4240], [1440, 1440, 12240, 2880, 3840, 4160, 3840, 4160, 3440, 4960, 3120, 5920, 3840, 5680, 3840, 5680], [10800, 10800, 10080, 12240, 1680, 2000, 1680, 2000, 1280, 2800, 960, 3760, 1680, 3520, 1680, 3520], [2720, 2720, 2000, 4160, 16640, 960, 1280, 8640, 4080, 3040, 8240, 2080, 3200, 3760, 3200, 3760], [2400, 2400, 1680, 3840, 960, 16640, 8640, 1280, 8240, 2080, 4080, 3040, 4800, 2800, 4800, 2800], [2720, 2720, 2000, 4160, 1280, 8640, 16640, 960, 4080, 3040, 8240, 2080, 3200, 3760, 3200, 3760], [2400, 2400, 1680, 3840, 8640, 1280, 960, 16640, 8240, 2080, 4080, 3040, 4800, 2800, 4800, 2800], [3520, 3520, 2800, 4960, 2080, 3040, 2080, 3040, 13840, 2560, 1360, 5440, 7840, 3280, 7840, 3280], [2000, 2000, 1280, 3440, 8240, 4080, 8240, 4080, 3360, 13840, 7520, 1360, 2480, 3040, 2480, 3040], [4480, 4480, 3760, 5920, 3040, 2080, 3040, 2080, 1360, 5440, 13840, 2560, 3040, 6160, 3040, 6160], [1680, 1680, 960, 3120, 4080, 8240, 4080, 8240, 7520, 1360, 3360, 13840, 4080, 2080, 4080, 2080], [4240, 4240, 3520, 5680, 2800, 3760, 2800, 3760, 3040, 3280, 2080, 6160, 15472, 1696, 1648, 6304], [2400, 2400, 1680, 3840, 4800, 3200, 4800, 3200, 2480, 7840, 4080, 3040, 1344, 15472, 8256, 1648], [4240, 4240, 3520, 5680, 2800, 3760, 2800, 3760, 3040, 3280, 2080, 6160, 1648, 6304, 15472, 1696], [2400, 2400, 1680, 3840, 4800, 3200, 4800, 3200, 2480, 7840, 4080, 3040, 8256, 1648, 1344, 15472]]⟩
theorem row042_inv : checkMatrix row042 row042_w = true := by decide +kernel
def row043_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 2, 1, 2, 2, 2], 1188, 451, [[2376, 0, 1089, 198, 462, 297, 462, 297, 462, 297, 330, 330], [0, 2376, 1089, 198, 462, 297, 462, 297, 462, 297, 330, 330], [198, 198, 1287, 396, 660, 495, 660, 495, 660, 495, 528, 528], [1089, 1089, 990, 1287, 363, 198, 363, 198, 363, 198, 231, 231], [297, 297, 198, 495, 1623, 378, 327, 702, 327, 702, 627, 627], [462, 462, 363, 660, 240, 1623, 672, 327, 672, 327, 396, 396], [297, 297, 198, 495, 327, 702, 1623, 378, 327, 702, 627, 627], [462, 462, 363, 660, 672, 327, 240, 1623, 672, 327, 396, 396], [297, 297, 198, 495, 327, 702, 327, 702, 1623, 378, 627, 627], [462, 462, 363, 660, 672, 327, 672, 327, 240, 1623, 396, 396], [330, 330, 231, 528, 396, 627, 396, 627, 396, 627, 1848, 264], [330, 330, 231, 528, 396, 627, 396, 627, 396, 627, 264, 1848]]⟩
theorem row043_inv : checkMatrix row043 row043_w = true := by decide +kernel
def row044_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 3, 3, 3], 2604, 975, [[5208, 0, 2418, 372, 1320, 522, 1284, 594, 828, 708, 828, 708, 732, 732], [0, 5208, 2418, 372, 1320, 522, 1284, 594, 828, 708, 828, 708, 732, 732], [372, 372, 2790, 744, 1692, 894, 1656, 966, 1200, 1080, 1200, 1080, 1104, 1104], [2418, 2418, 2232, 2790, 1134, 336, 1098, 408, 642, 522, 642, 522, 546, 546], [522, 522, 336, 894, 3270, 792, 378, 1368, 1938, 978, 1938, 978, 1170, 1170], [1320, 1320, 1134, 1692, 624, 3270, 2016, 486, 552, 852, 552, 852, 792, 792], [594, 594, 408, 966, 486, 1368, 3306, 936, 834, 1554, 834, 1554, 1410, 1410], [1284, 1284, 1098, 1656, 2016, 378, 552, 3306, 1104, 564, 1104, 564, 672, 672], [708, 708, 522, 1080, 852, 978, 564, 1554, 3612, 792, 636, 1536, 1356, 1356], [828, 828, 642, 1200, 552, 1938, 1104, 834, 408, 3612, 1896, 636, 888, 888], [708, 708, 522, 1080, 852, 978, 564, 1554, 636, 1536, 3612, 792, 1356, 1356], [828, 828, 642, 1200, 552, 1938, 1104, 834, 1896, 636, 408, 3612, 888, 888], [732, 732, 546, 1104, 792, 1170, 672, 1410, 888, 1356, 888, 1356, 4040, 568], [732, 732, 546, 1104, 792, 1170, 672, 1410, 888, 1356, 888, 1356, 568, 4040]]⟩
theorem row044_inv : checkMatrix row044 row044_w = true := by decide +kernel
end Kemeny.Bounds
end InvPart2Source
noncomputable section SmallPart2Source
namespace Kemeny.Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem row023_small : (shortMax row023 && shortMin row023) = true := by decide +kernel
theorem row024_small : (shortMax row024 && shortMin row024) = true := by decide +kernel
theorem row025_small : (shortMax row025 && shortMin row025) = true := by decide +kernel
theorem row026_small : (shortMax row026 && shortMin row026) = true := by decide +kernel
theorem row027_small : (shortMax row027 && shortMin row027) = true := by decide +kernel
theorem row028_small : (shortMax row028 && shortMin row028) = true := by decide +kernel
theorem row029_small : (shortMax row029 && shortMin row029) = true := by decide +kernel
theorem row030_small : (shortMax row030 && shortMin row030) = true := by decide +kernel
theorem row031_small : (shortMax row031 && shortMin row031) = true := by decide +kernel
theorem row032_small : (shortMax row032 && shortMin row032) = true := by decide +kernel
theorem row033_small : (shortMax row033 && shortMin row033) = true := by decide +kernel
theorem row034_small : (shortMax row034 && shortMin row034) = true := by decide +kernel
theorem row035_small : (shortMax row035 && shortMin row035) = true := by decide +kernel
theorem row036_small : (shortMax row036 && shortMin row036) = true := by decide +kernel
theorem row037_small : (shortMax row037 && shortMin row037) = true := by decide +kernel
theorem row038_small : (shortMax row038 && shortMin row038) = true := by decide +kernel
theorem row039_small : (shortMax row039 && shortMin row039) = true := by decide +kernel
theorem row040_small : (shortMax row040 && shortMin row040) = true := by decide +kernel
theorem row041_small : (shortMax row041 && shortMin row041) = true := by decide +kernel
theorem row042_small : (shortMax row042 && shortMin row042) = true := by decide +kernel
theorem row043_small : (shortMax row043 && shortMin row043) = true := by decide +kernel
theorem row044_small : (shortMax row044 && shortMin row044) = true := by decide +kernel
end Kemeny.Bounds
end SmallPart2Source
noncomputable section BoundPart3Source
namespace Kemeny.Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def row045 : Row := ⟨1000112122222, [3, 1, 1, 2, 3, 3], [[180, 144, 184, 184, 213, 213], [144, 72, 112, 112, 141, 141], [184, 112, 108, 124, 145, 145], [184, 112, 124, 108, 145, 145], [213, 141, 145, 145, 126, 150], [213, 141, 145, 145, 150, 126]], 36, [50, 0, 0, 0, 11, 11], 13686, 14544⟩
theorem row045_ok : check row045 = true := by decide +kernel
def row046 : Row := ⟨1000112132424353545, [3, 1, 1, 1, 1, 2, 1, 2, 1], [[240, 192, 240, 240, 280, 280, 280, 280, 258], [192, 96, 144, 144, 184, 184, 184, 184, 162], [240, 144, 132, 156, 178, 178, 190, 190, 162], [240, 144, 156, 132, 190, 190, 178, 178, 162], [280, 184, 178, 190, 177, 193, 215, 215, 178], [280, 184, 178, 190, 193, 177, 215, 215, 178], [280, 184, 190, 178, 215, 215, 177, 193, 178], [280, 184, 190, 178, 215, 215, 193, 177, 178], [258, 162, 162, 162, 178, 178, 178, 178, 132]], 48, [8, 0, 0, 0, 1, 1, 1, 1, 0], 3040, 3600⟩
theorem row046_ok : check row046 = true := by decide +kernel
def row047 : Row := ⟨100011313232323, [3, 1, 1, 2, 1, 2, 2], [[70, 56, 72, 72, 82, 82, 82], [56, 28, 44, 44, 54, 54, 54], [72, 44, 43, 49, 56, 56, 56], [72, 44, 49, 43, 56, 56, 56], [82, 54, 56, 56, 48, 54, 54], [82, 54, 56, 56, 54, 48, 54], [82, 54, 56, 56, 54, 54, 48]], 14, [15, 0, 0, 0, 2, 2, 2], 1542, 1512⟩
theorem row047_ok : check row047 = true := by decide +kernel
def row048 : Row := ⟨10001111111, [3, 1, 3, 3, 3], [[175, 140, 202, 202, 202], [140, 70, 132, 132, 132], [202, 132, 119, 144, 144], [202, 132, 144, 119, 144], [202, 132, 144, 144, 119]], 35, [199, 0, 27, 27, 27], 51187, 25270⟩
theorem row048_ok : check row048 = true := by decide +kernel
def row049 : Row := ⟨10001121423243434, [3, 1, 1, 1, 1, 1, 1, 2], [[1700, 1360, 1740, 1740, 1890, 1900, 1968, 1968], [1360, 680, 1060, 1060, 1210, 1220, 1288, 1288], [1740, 1060, 1025, 1175, 1230, 1245, 1333, 1333], [1740, 1060, 1175, 1025, 1270, 1275, 1323, 1323], [1890, 1210, 1230, 1270, 1100, 1270, 1298, 1298], [1900, 1220, 1245, 1275, 1270, 1145, 1353, 1353], [1968, 1288, 1333, 1323, 1298, 1353, 1193, 1329], [1968, 1288, 1333, 1323, 1298, 1353, 1329, 1193]], 340, [707, 0, 0, 0, 0, 0, 134, 134], 1729324, 1555500⟩
theorem row049_ok : check row049 = true := by decide +kernel
def row050 : Row := ⟨100021213132323, [3, 1, 1, 1, 2, 1, 2], [[1400, 1120, 1520, 1616, 1616, 1535, 1535], [1120, 560, 960, 1056, 1056, 975, 975], [1520, 960, 880, 1056, 1056, 1055, 1055], [1616, 1056, 1056, 976, 1088, 1111, 1111], [1616, 1056, 1056, 1088, 976, 1111, 1111], [1535, 975, 1055, 1111, 1111, 920, 1060], [1535, 975, 1055, 1111, 1111, 1060, 920]], 280, [146, 0, 0, 27, 27, 0, 0], 291664, 213040⟩
theorem row050_ok : check row050 = true := by decide +kernel
def row051 : Row := ⟨1000212121222, [3, 1, 1, 2, 2, 3], [[540, 432, 616, 616, 616, 621], [432, 216, 400, 400, 400, 405], [616, 400, 360, 408, 408, 445], [616, 400, 408, 360, 408, 445], [616, 400, 408, 408, 360, 445], [621, 405, 445, 445, 445, 378]], 108, [52, 0, 3, 3, 3, 11], 40455, 19872⟩
theorem row051_ok : check row051 = true := by decide +kernel
def row052 : Row := ⟨100011213232323, [3, 1, 1, 1, 1, 2, 2], [[90, 72, 92, 92, 103, 103, 103], [72, 36, 56, 56, 67, 67, 67], [92, 56, 54, 62, 69, 69, 69], [92, 56, 62, 54, 69, 69, 69], [103, 67, 69, 69, 62, 71, 71], [103, 67, 69, 69, 71, 62, 71], [103, 67, 69, 69, 71, 71, 62]], 18, [105, 0, 0, 0, 13, 13, 13], 13467, 11052⟩
theorem row052_ok : check row052 = true := by decide +kernel
def row053 : Row := ⟨1000112132425343545, [3, 1, 1, 1, 1, 1, 1, 1, 1], [[360, 288, 368, 368, 404, 404, 404, 404, 414], [288, 144, 224, 224, 260, 260, 260, 260, 270], [368, 224, 216, 248, 264, 264, 272, 272, 278], [368, 224, 248, 216, 272, 272, 264, 264, 278], [404, 260, 264, 272, 243, 273, 275, 281, 278], [404, 260, 264, 272, 273, 243, 281, 275, 278], [404, 260, 272, 264, 275, 281, 243, 273, 278], [404, 260, 272, 264, 281, 275, 273, 243, 278], [414, 270, 278, 278, 278, 278, 278, 278, 252]], 72, [3, 0, 0, 0, 0, 0, 0, 0, 1], 1494, 1200⟩
theorem row053_ok : check row053 = true := by decide +kernel
def row054 : Row := ⟨10004121314232434, [3, 1, 1, 1, 1, 1, 1, 1], [[95, 76, 108, 108, 104, 108, 104, 104], [76, 38, 70, 70, 66, 70, 66, 66], [108, 70, 65, 73, 72, 73, 72, 74], [108, 70, 73, 65, 72, 73, 74, 72], [104, 66, 72, 72, 62, 74, 72, 72], [108, 70, 73, 73, 74, 65, 72, 72], [104, 66, 72, 74, 72, 72, 62, 72], [104, 66, 74, 72, 72, 72, 72, 62]], 19, [113, 0, 13, 13, 0, 13, 0, 0], 14947, 9424⟩
theorem row054_ok : check row054 = true := by decide +kernel
def row055 : Row := ⟨10001121324243434, [3, 1, 1, 1, 1, 2, 1, 2], [[325, 260, 330, 330, 368, 368, 368, 368], [260, 130, 200, 200, 238, 238, 238, 238], [330, 200, 190, 220, 238, 238, 248, 248], [330, 200, 220, 190, 248, 248, 238, 238], [368, 238, 238, 248, 223, 249, 261, 261], [368, 238, 238, 248, 249, 223, 261, 261], [368, 238, 248, 238, 261, 261, 223, 249], [368, 238, 248, 238, 261, 261, 249, 223]], 65, [478, 0, 0, 0, 43, 43, 43, 43], 218646, 183300⟩
theorem row055_ok : check row055 = true := by decide +kernel
def row056 : Row := ⟨100031213132323, [3, 1, 1, 1, 2, 1, 2], [[560, 448, 630, 632, 632, 632, 632], [448, 224, 406, 408, 408, 408, 408], [630, 406, 364, 422, 422, 422, 422], [632, 408, 422, 379, 427, 445, 445], [632, 408, 422, 427, 379, 445, 445], [632, 408, 422, 445, 445, 379, 427], [632, 408, 422, 445, 445, 427, 379]], 112, [104, 0, 0, 9, 9, 9, 9], 80992, 39984⟩
theorem row056_ok : check row056 = true := by decide +kernel
def row057 : Row := ⟨1000212121212, [3, 1, 1, 2, 2, 2], [[55, 44, 62, 62, 62, 62], [44, 22, 40, 40, 40, 40], [62, 40, 37, 43, 43, 43], [62, 40, 43, 37, 43, 43], [62, 40, 43, 43, 37, 43], [62, 40, 43, 43, 43, 37]], 11, [82, 0, 7, 7, 7, 7], 6246, 3036⟩
theorem row057_ok : check row057 = true := by decide +kernel
def row058 : Row := ⟨101020213132233, [1, 1, 2, 1, 2, 3, 3], [[10, 16, 16, 16, 16, 20, 20], [16, 16, 18, 22, 22, 21, 26], [16, 18, 16, 22, 22, 21, 26], [16, 22, 22, 16, 18, 26, 21], [16, 22, 22, 18, 16, 26, 21], [20, 21, 21, 26, 26, 20, 30], [20, 26, 26, 21, 21, 30, 20]], 5, [0, 0, 0, 0, 0, 1, 1], 50, 56⟩
theorem row058_ok : check row058 = true := by decide +kernel
def row059 : Row := ⟨1010102112222, [1, 2, 1, 3, 3, 3], [[48, 54, 48, 63, 74, 74], [54, 48, 48, 63, 74, 74], [48, 48, 30, 60, 56, 56], [63, 63, 60, 60, 86, 86], [74, 74, 56, 86, 55, 64], [74, 74, 56, 86, 64, 55]], 15, [0, 0, 0, 53, 26, 26], 7652, 5910⟩
theorem row059_ok : check row059 = true := by decide +kernel
def row060 : Row := ⟨10101021223343444, [1, 2, 1, 1, 1, 1, 2, 3], [[57, 62, 59, 59, 56, 74, 74, 86], [62, 57, 59, 59, 56, 74, 74, 86], [59, 59, 48, 54, 48, 66, 66, 78], [59, 59, 54, 48, 48, 66, 66, 78], [56, 56, 48, 48, 30, 48, 48, 60], [74, 74, 66, 66, 48, 48, 54, 63], [74, 74, 66, 66, 48, 54, 48, 63], [86, 86, 78, 78, 60, 63, 63, 60]], 15, [26, 26, 0, 0, 0, 0, 0, 53], 7652, 7710⟩
theorem row060_ok : check row060 = true := by decide +kernel
def row061 : Row := ⟨1000102111222, [3, 1, 1, 3, 1, 3], [[24, 24, 24, 31, 26, 31], [24, 16, 20, 24, 20, 26], [24, 20, 16, 26, 20, 24], [31, 24, 26, 24, 24, 31], [26, 20, 20, 24, 16, 24], [31, 26, 24, 31, 24, 24]], 6, [1, 0, 0, 1, 0, 1], 86, 72⟩
theorem row061_ok : check row061 = true := by decide +kernel
def row062 : Row := ⟨102020212131333, [1, 2, 2, 1, 1, 2, 3], [[18, 20, 20, 18, 24, 24, 28], [20, 18, 20, 18, 24, 24, 28], [20, 20, 18, 18, 24, 24, 28], [18, 18, 18, 10, 16, 16, 20], [24, 24, 24, 16, 16, 18, 21], [24, 24, 24, 16, 18, 16, 21], [28, 28, 28, 20, 21, 21, 20]], 5, [4, 4, 4, 0, 0, 0, 13], 596, 450⟩
theorem row062_ok : check row062 = true := by decide +kernel
def row063 : Row := ⟨1000101121222, [3, 1, 2, 1, 2, 3], [[32, 33, 33, 37, 37, 44], [33, 24, 28, 30, 30, 37], [33, 28, 24, 30, 30, 37], [37, 30, 30, 24, 28, 33], [37, 30, 30, 28, 24, 33], [44, 37, 37, 33, 33, 32]], 8, [1, 0, 0, 0, 0, 1], 76, 72⟩
theorem row063_ok : check row063 = true := by decide +kernel
def row064 : Row := ⟨10000011111, [3, 3, 1, 3, 3], [[55, 64, 56, 82, 82], [64, 55, 56, 82, 82], [56, 56, 30, 56, 56], [82, 82, 56, 55, 64], [82, 82, 56, 64, 55]], 15, [1, 1, 0, 1, 1], 283, 118⟩
theorem row064_ok : check row064 = true := by decide +kernel
def row065 : Row := ⟨101010212233333, [1, 2, 1, 1, 1, 3, 3], [[57, 62, 59, 59, 56, 82, 82], [62, 57, 59, 59, 56, 82, 82], [59, 59, 48, 54, 48, 74, 74], [59, 59, 54, 48, 48, 74, 74], [56, 56, 48, 48, 30, 56, 56], [82, 82, 74, 74, 56, 55, 64], [82, 82, 74, 74, 56, 64, 55]], 15, [1, 1, 0, 0, 0, 1, 1], 283, 186⟩
theorem row065_ok : check row065 = true := by decide +kernel
def row066 : Row := ⟨1010102122334354545, [1, 2, 1, 1, 1, 1, 1, 1, 2], [[57, 62, 59, 59, 56, 74, 74, 82, 82], [62, 57, 59, 59, 56, 74, 74, 82, 82], [59, 59, 48, 54, 48, 66, 66, 74, 74], [59, 59, 54, 48, 48, 66, 66, 74, 74], [56, 56, 48, 48, 30, 48, 48, 56, 56], [74, 74, 66, 66, 48, 48, 54, 59, 59], [74, 74, 66, 66, 48, 54, 48, 59, 59], [82, 82, 74, 74, 56, 59, 59, 57, 62], [82, 82, 74, 74, 56, 59, 59, 62, 57]], 15, [1, 1, 0, 0, 0, 0, 0, 1, 1], 283, 254⟩
theorem row066_ok : check row066 = true := by decide +kernel
end Kemeny.Bounds
end BoundPart3Source
noncomputable section InvPart3Source
namespace Kemeny.Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def row045_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 2, 2, 2, 2, 2], 144, 57, [[288, 0, 132, 24, 72, 36, 72, 36, 42, 42, 42, 42], [0, 288, 132, 24, 72, 36, 72, 36, 42, 42, 42, 42], [24, 24, 156, 48, 96, 60, 96, 60, 66, 66, 66, 66], [132, 132, 120, 156, 60, 24, 60, 24, 30, 30, 30, 30], [36, 36, 24, 60, 188, 56, 28, 88, 78, 78, 78, 78], [72, 72, 60, 96, 32, 188, 112, 28, 42, 42, 42, 42], [36, 36, 24, 60, 28, 88, 188, 56, 78, 78, 78, 78], [72, 72, 60, 96, 112, 28, 32, 188, 42, 42, 42, 42], [42, 42, 30, 66, 42, 78, 42, 78, 222, 42, 72, 72], [42, 42, 30, 66, 42, 78, 42, 78, 42, 222, 72, 72], [42, 42, 30, 66, 42, 78, 42, 78, 72, 72, 222, 42], [42, 42, 30, 66, 42, 78, 42, 78, 72, 72, 42, 222]]⟩
theorem row045_inv : checkMatrix row045 row045_w = true := by decide +kernel
def row046_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 5, 3, 5, 4, 5], 144, 48, [[288, 0, 136, 16, 72, 24, 72, 24, 44, 32, 44, 32, 44, 32, 44, 32, 36, 36], [0, 288, 136, 16, 72, 24, 72, 24, 44, 32, 44, 32, 44, 32, 44, 32, 36, 36], [16, 16, 152, 32, 88, 40, 88, 40, 60, 48, 60, 48, 60, 48, 60, 48, 52, 52], [136, 136, 128, 152, 64, 16, 64, 16, 36, 24, 36, 24, 36, 24, 36, 24, 28, 28], [24, 24, 16, 40, 168, 48, 24, 48, 104, 56, 104, 56, 32, 56, 32, 56, 96, 24], [72, 72, 64, 88, 36, 168, 108, 24, 26, 32, 26, 32, 62, 32, 62, 32, 18, 54], [24, 24, 16, 40, 24, 48, 168, 48, 32, 56, 32, 56, 104, 56, 104, 56, 24, 96], [72, 72, 64, 88, 108, 24, 36, 168, 62, 32, 62, 32, 26, 32, 26, 32, 54, 18], [32, 32, 24, 48, 32, 56, 32, 56, 208, 16, 16, 112, 40, 64, 40, 64, 104, 32], [44, 44, 36, 60, 26, 104, 62, 32, 13, 208, 109, 16, 43, 40, 43, 40, 53, 35], [32, 32, 24, 48, 32, 56, 32, 56, 16, 112, 208, 16, 40, 64, 40, 64, 104, 32], [44, 44, 36, 60, 26, 104, 62, 32, 109, 16, 13, 208, 43, 40, 43, 40, 53, 35], [32, 32, 24, 48, 32, 56, 32, 56, 40, 64, 40, 64, 208, 16, 16, 112, 32, 104], [44, 44, 36, 60, 62, 32, 26, 104, 43, 40, 43, 40, 13, 208, 109, 16, 35, 53], [32, 32, 24, 48, 32, 56, 32, 56, 40, 64, 40, 64, 16, 112, 208, 16, 32, 104], [44, 44, 36, 60, 62, 32, 26, 104, 43, 40, 43, 40, 109, 16, 13, 208, 35, 53], [36, 36, 28, 52, 54, 24, 18, 96, 35, 32, 35, 32, 53, 104, 53, 104, 171, 45], [36, 36, 28, 52, 18, 96, 54, 24, 53, 104, 53, 104, 35, 32, 35, 32, 45, 171]]⟩
theorem row046_inv : checkMatrix row046 row046_w = true := by decide +kernel
def row047_w : Witness := ⟨[0, 0, 0, 1, 1, 3, 1, 3, 2, 3, 2, 3, 2, 3], 14, 5, [[28, 0, 13, 2, 7, 3, 7, 3, 3, 4, 3, 4, 3, 4], [0, 28, 13, 2, 7, 3, 7, 3, 3, 4, 3, 4, 3, 4], [2, 2, 15, 4, 9, 5, 9, 5, 5, 6, 5, 6, 5, 6], [13, 13, 12, 15, 6, 2, 6, 2, 2, 3, 2, 3, 2, 3], [3, 3, 2, 5, 18, 4, 2, 8, 6, 7, 6, 7, 6, 7], [7, 7, 6, 9, 3, 18, 11, 2, 3, 4, 3, 4, 3, 4], [3, 3, 2, 5, 2, 8, 18, 4, 6, 7, 6, 7, 6, 7], [7, 7, 6, 9, 11, 2, 3, 18, 3, 4, 3, 4, 3, 4], [4, 4, 3, 6, 4, 7, 4, 7, 20, 3, 4, 7, 4, 7], [3, 3, 2, 5, 3, 6, 3, 6, 3, 20, 11, 4, 11, 4], [4, 4, 3, 6, 4, 7, 4, 7, 4, 7, 20, 3, 4, 7], [3, 3, 2, 5, 3, 6, 3, 6, 11, 4, 3, 20, 11, 4], [4, 4, 3, 6, 4, 7, 4, 7, 4, 7, 4, 7, 20, 3], [3, 3, 2, 5, 3, 6, 3, 6, 11, 4, 11, 4, 3, 20]]⟩
theorem row047_inv : checkMatrix row047 row047_w = true := by decide +kernel
def row048_w : Witness := ⟨[0, 0, 0, 1, 1, 1, 1, 1, 1, 1], 700, 273, [[1400, 0, 630, 140, 210, 210, 210, 210, 210, 210], [0, 1400, 630, 140, 210, 210, 210, 210, 210, 210], [140, 140, 770, 280, 350, 350, 350, 350, 350, 350], [630, 630, 560, 770, 140, 140, 140, 140, 140, 140], [210, 210, 140, 350, 1040, 200, 320, 320, 320, 320], [210, 210, 140, 350, 200, 1040, 320, 320, 320, 320], [210, 210, 140, 350, 320, 320, 1040, 200, 320, 320], [210, 210, 140, 350, 320, 320, 200, 1040, 320, 320], [210, 210, 140, 350, 320, 320, 320, 320, 1040, 200], [210, 210, 140, 350, 320, 320, 320, 320, 200, 1040]]⟩
theorem row048_inv : checkMatrix row048 row048_w = true := by decide +kernel
def row049_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4], 87040, 30365, [[174080, 0, 81600, 10880, 43920, 15520, 43120, 17120, 27920, 19120, 26080, 22800, 20800, 24560, 20800, 24560], [0, 174080, 81600, 10880, 43920, 15520, 43120, 17120, 27920, 19120, 26080, 22800, 20800, 24560, 20800, 24560], [10880, 10880, 92480, 21760, 54800, 26400, 54000, 28000, 38800, 30000, 36960, 33680, 31680, 35440, 31680, 35440], [81600, 81600, 76160, 92480, 38480, 10080, 37680, 11680, 22480, 13680, 20640, 17360, 15360, 19120, 15360, 19120], [15520, 15520, 10080, 26400, 108080, 20800, 10000, 42880, 61360, 26960, 62080, 25520, 41440, 32400, 41440, 32400], [43920, 43920, 38480, 54800, 20000, 108080, 67840, 12400, 19360, 23360, 16240, 29600, 18640, 28800, 18640, 28800], [17120, 17120, 11680, 28000, 12400, 42880, 108880, 24000, 27120, 43920, 22720, 52720, 32800, 49360, 32800, 49360], [43120, 43120, 37680, 54000, 67840, 10000, 18400, 108880, 36480, 14880, 35920, 16000, 22960, 20320, 22960, 20320], [19120, 19120, 13680, 30000, 23360, 26960, 14880, 43920, 114880, 21600, 17040, 43200, 65520, 27040, 65520, 27040], [27920, 27920, 22480, 38800, 19360, 61360, 36480, 27120, 13600, 114880, 61680, 18720, 18000, 33280, 18000, 33280], [22800, 22800, 17360, 33680, 29600, 25520, 16000, 52720, 18720, 43200, 118000, 18720, 28240, 48640, 28240, 48640], [26080, 26080, 20640, 36960, 16240, 62080, 35920, 22720, 61680, 17040, 11200, 118000, 36640, 22480, 36640, 22480], [24560, 24560, 19120, 35440, 28800, 32400, 20320, 49360, 33280, 27040, 22480, 48640, 123184, 15072, 18736, 49888], [20800, 20800, 15360, 31680, 18640, 41440, 22960, 32800, 18000, 65520, 36640, 28240, 12928, 123184, 65152, 18736], [24560, 24560, 19120, 35440, 28800, 32400, 20320, 49360, 33280, 27040, 22480, 48640, 18736, 49888, 123184, 15072], [20800, 20800, 15360, 31680, 18640, 41440, 22960, 32800, 18000, 65520, 36640, 28240, 65152, 18736, 12928, 123184]]⟩
theorem row049_inv : checkMatrix row049 row049_w = true := by decide +kernel
def row050_w : Witness := ⟨[0, 0, 0, 2, 1, 2, 1, 3, 1, 3, 2, 3, 2, 3], 27440, 9600, [[54880, 0, 25480, 3920, 5320, 10640, 7000, 7280, 7000, 7280, 10360, 6160, 10360, 6160], [0, 54880, 25480, 3920, 5320, 10640, 7000, 7280, 7000, 7280, 10360, 6160, 10360, 6160], [3920, 3920, 29400, 7840, 9240, 14560, 10920, 11200, 10920, 11200, 14280, 10080, 14280, 10080], [25480, 25480, 23520, 29400, 3360, 8680, 5040, 5320, 5040, 5320, 8400, 4200, 8400, 4200], [10640, 10640, 8680, 14560, 35560, 5600, 5880, 10080, 5880, 10080, 15120, 7000, 15120, 7000], [5320, 5320, 3360, 9240, 6720, 35560, 20160, 8680, 20160, 8680, 5880, 13440, 5880, 13440], [7280, 7280, 5320, 11200, 8680, 10080, 38584, 5152, 5656, 16128, 7840, 15400, 7840, 15400], [7000, 7000, 5040, 10920, 20160, 5880, 3808, 38584, 20272, 5656, 9520, 9240, 9520, 9240], [7280, 7280, 5320, 11200, 8680, 10080, 5656, 16128, 38584, 5152, 7840, 15400, 7840, 15400], [7000, 7000, 5040, 10920, 20160, 5880, 20272, 5656, 3808, 38584, 9520, 9240, 9520, 9240], [6160, 6160, 4200, 10080, 13440, 7000, 9240, 15400, 9240, 15400, 36855, 6195, 5985, 16485], [10360, 10360, 8400, 14280, 5880, 15120, 9520, 7840, 9520, 7840, 4795, 36855, 15085, 5985], [6160, 6160, 4200, 10080, 13440, 7000, 9240, 15400, 9240, 15400, 5985, 16485, 36855, 6195], [10360, 10360, 8400, 14280, 5880, 15120, 9520, 7840, 9520, 7840, 15085, 5985, 4795, 36855]]⟩
theorem row050_inv : checkMatrix row050 row050_w = true := by decide +kernel
def row051_w : Witness := ⟨[0, 0, 0, 2, 1, 2, 1, 2, 1, 2, 2, 2], 432, 153, [[864, 0, 396, 72, 96, 132, 96, 132, 96, 132, 126, 126], [0, 864, 396, 72, 96, 132, 96, 132, 96, 132, 126, 126], [72, 72, 468, 144, 168, 204, 168, 204, 168, 204, 198, 198], [396, 396, 360, 468, 60, 96, 60, 96, 60, 96, 90, 90], [132, 132, 96, 204, 596, 104, 116, 200, 116, 200, 186, 186], [96, 96, 60, 168, 80, 596, 320, 116, 320, 116, 150, 150], [132, 132, 96, 204, 116, 200, 596, 104, 116, 200, 186, 186], [96, 96, 60, 168, 320, 116, 80, 596, 320, 116, 150, 150], [132, 132, 96, 204, 116, 200, 116, 200, 596, 104, 186, 186], [96, 96, 60, 168, 320, 116, 320, 116, 80, 596, 150, 150], [126, 126, 90, 198, 150, 186, 150, 186, 150, 186, 630, 90], [126, 126, 90, 198, 150, 186, 150, 186, 150, 186, 90, 630]]⟩
theorem row051_inv : checkMatrix row051 row051_w = true := by decide +kernel
def row052_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 3, 2, 3], 3528, 1314, [[7056, 0, 3276, 504, 1764, 756, 1764, 756, 1008, 1008, 1008, 1008, 1008, 1008], [0, 7056, 3276, 504, 1764, 756, 1764, 756, 1008, 1008, 1008, 1008, 1008, 1008], [504, 504, 3780, 1008, 2268, 1260, 2268, 1260, 1512, 1512, 1512, 1512, 1512, 1512], [3276, 3276, 3024, 3780, 1512, 504, 1512, 504, 756, 756, 756, 756, 756, 756], [756, 756, 504, 1260, 4480, 1120, 560, 1904, 2156, 1372, 2156, 1372, 2156, 1372], [1764, 1764, 1512, 2268, 784, 4480, 2744, 560, 812, 1204, 812, 1204, 812, 1204], [756, 756, 504, 1260, 560, 1904, 4480, 1120, 1372, 2156, 1372, 2156, 1372, 2156], [1764, 1764, 1512, 2268, 2744, 560, 784, 4480, 1204, 812, 1204, 812, 1204, 812], [1008, 1008, 756, 1512, 1204, 1372, 812, 2156, 5054, 742, 1085, 2065, 1085, 2065], [1008, 1008, 756, 1512, 812, 2156, 1204, 1372, 742, 5054, 2065, 1085, 2065, 1085], [1008, 1008, 756, 1512, 1204, 1372, 812, 2156, 1085, 2065, 5054, 742, 1085, 2065], [1008, 1008, 756, 1512, 812, 2156, 1204, 1372, 2065, 1085, 742, 5054, 2065, 1085], [1008, 1008, 756, 1512, 1204, 1372, 812, 2156, 1085, 2065, 1085, 2065, 5054, 742], [1008, 1008, 756, 1512, 812, 2156, 1204, 1372, 2065, 1085, 2065, 1085, 742, 5054]]⟩
theorem row052_inv : checkMatrix row052 row052_w = true := by decide +kernel
def row053_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5], 72, 24, [[144, 0, 68, 8, 36, 12, 36, 12, 22, 16, 22, 16, 22, 16, 22, 16, 18, 18], [0, 144, 68, 8, 36, 12, 36, 12, 22, 16, 22, 16, 22, 16, 22, 16, 18, 18], [8, 8, 76, 16, 44, 20, 44, 20, 30, 24, 30, 24, 30, 24, 30, 24, 26, 26], [68, 68, 64, 76, 32, 8, 32, 8, 18, 12, 18, 12, 18, 12, 18, 12, 14, 14], [12, 12, 8, 20, 88, 16, 8, 32, 50, 20, 50, 20, 18, 36, 18, 36, 30, 30], [36, 36, 32, 44, 16, 88, 56, 8, 14, 20, 14, 20, 30, 12, 30, 12, 18, 18], [12, 12, 8, 20, 8, 32, 88, 16, 18, 36, 18, 36, 50, 20, 50, 20, 30, 30], [36, 36, 32, 44, 56, 8, 16, 88, 30, 12, 30, 12, 14, 20, 14, 20, 18, 18], [16, 16, 12, 24, 20, 20, 12, 36, 96, 12, 12, 36, 16, 52, 28, 28, 52, 16], [22, 22, 18, 30, 14, 50, 30, 18, 9, 96, 51, 12, 25, 16, 19, 28, 13, 31], [16, 16, 12, 24, 20, 20, 12, 36, 12, 36, 96, 12, 28, 28, 16, 52, 16, 52], [22, 22, 18, 30, 14, 50, 30, 18, 51, 12, 9, 96, 19, 28, 25, 16, 31, 13], [16, 16, 12, 24, 12, 36, 20, 20, 16, 52, 28, 28, 96, 12, 12, 36, 52, 16], [22, 22, 18, 30, 30, 18, 14, 50, 25, 16, 19, 28, 9, 96, 51, 12, 13, 31], [16, 16, 12, 24, 12, 36, 20, 20, 28, 28, 16, 52, 12, 36, 96, 12, 16, 52], [22, 22, 18, 30, 30, 18, 14, 50, 19, 28, 25, 16, 51, 12, 9, 96, 31, 13], [18, 18, 14, 26, 18, 30, 18, 30, 31, 16, 13, 52, 31, 16, 13, 52, 99, 9], [18, 18, 14, 26, 18, 30, 18, 30, 13, 52, 31, 16, 13, 52, 31, 16, 9, 99]]⟩
theorem row053_inv : checkMatrix row053 row053_w = true := by decide +kernel
def row054_w : Witness := ⟨[0, 0, 0, 4, 1, 2, 1, 3, 1, 4, 2, 3, 2, 4, 3, 4], 1216, 399, [[2432, 0, 1140, 152, 304, 304, 304, 304, 228, 456, 304, 304, 228, 456, 228, 456], [0, 2432, 1140, 152, 304, 304, 304, 304, 228, 456, 304, 304, 228, 456, 228, 456], [152, 152, 1292, 304, 456, 456, 456, 456, 380, 608, 456, 456, 380, 608, 380, 608], [1140, 1140, 1064, 1292, 228, 228, 228, 228, 152, 380, 228, 228, 152, 380, 152, 380], [304, 304, 228, 456, 1632, 160, 224, 544, 276, 440, 864, 224, 852, 248, 468, 376], [304, 304, 228, 456, 160, 1632, 864, 224, 852, 248, 224, 544, 276, 440, 468, 376], [304, 304, 228, 456, 224, 544, 1632, 160, 276, 440, 224, 864, 468, 376, 852, 248], [304, 304, 228, 456, 864, 224, 160, 1632, 852, 248, 544, 224, 468, 376, 276, 440], [456, 456, 380, 608, 248, 440, 248, 440, 1580, 208, 376, 376, 236, 656, 236, 656], [228, 228, 152, 380, 852, 276, 852, 276, 200, 1580, 468, 468, 584, 236, 584, 236], [304, 304, 228, 456, 544, 224, 224, 864, 468, 376, 1632, 160, 276, 440, 852, 248], [304, 304, 228, 456, 224, 864, 544, 224, 468, 376, 160, 1632, 852, 248, 276, 440], [456, 456, 380, 608, 440, 248, 376, 376, 236, 656, 248, 440, 1580, 208, 236, 656], [228, 228, 152, 380, 276, 852, 468, 468, 584, 236, 852, 276, 200, 1580, 584, 236], [456, 456, 380, 608, 376, 376, 440, 248, 236, 656, 440, 248, 236, 656, 1580, 208], [228, 228, 152, 380, 468, 468, 276, 852, 584, 236, 276, 852, 584, 236, 200, 1580]]⟩
theorem row054_inv : checkMatrix row054 row054_w = true := by decide +kernel
def row055_w : Witness := ⟨[0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 4], 16640, 5915, [[33280, 0, 15600, 2080, 8320, 3120, 8320, 3120, 5200, 4160, 5200, 4160, 5200, 4160, 5200, 4160], [0, 33280, 15600, 2080, 8320, 3120, 8320, 3120, 5200, 4160, 5200, 4160, 5200, 4160, 5200, 4160], [2080, 2080, 17680, 4160, 10400, 5200, 10400, 5200, 7280, 6240, 7280, 6240, 7280, 6240, 7280, 6240], [15600, 15600, 14560, 17680, 7280, 2080, 7280, 2080, 4160, 3120, 4160, 3120, 4160, 3120, 4160, 3120], [3120, 3120, 2080, 5200, 20400, 4960, 2480, 7520, 12160, 6000, 12160, 6000, 4480, 8560, 4480, 8560], [8320, 8320, 7280, 10400, 3840, 20400, 12800, 2480, 3280, 4800, 3280, 4800, 7120, 3520, 7120, 3520], [3120, 3120, 2080, 5200, 2480, 7520, 20400, 4960, 4480, 8560, 4480, 8560, 12160, 6000, 12160, 6000], [8320, 8320, 7280, 10400, 12800, 2480, 3840, 20400, 7120, 3520, 7120, 3520, 3280, 4800, 3280, 4800], [4160, 4160, 3120, 6240, 4800, 6000, 3520, 8560, 23184, 3712, 3216, 10368, 5520, 9600, 5520, 9600], [5200, 5200, 4160, 7280, 3280, 12160, 7120, 4480, 2208, 23184, 12192, 3216, 5280, 5520, 5280, 5520], [4160, 4160, 3120, 6240, 4800, 6000, 3520, 8560, 3216, 10368, 23184, 3712, 5520, 9600, 5520, 9600], [5200, 5200, 4160, 7280, 3280, 12160, 7120, 4480, 12192, 3216, 2208, 23184, 5280, 5520, 5280, 5520], [4160, 4160, 3120, 6240, 3520, 8560, 4800, 6000, 5520, 9600, 5520, 9600, 23184, 3712, 3216, 10368], [5200, 5200, 4160, 7280, 7120, 4480, 3280, 12160, 5280, 5520, 5280, 5520, 2208, 23184, 12192, 3216], [4160, 4160, 3120, 6240, 3520, 8560, 4800, 6000, 5520, 9600, 5520, 9600, 3216, 10368, 23184, 3712], [5200, 5200, 4160, 7280, 7120, 4480, 3280, 12160, 5280, 5520, 5280, 5520, 12192, 3216, 2208, 23184]]⟩
theorem row055_inv : checkMatrix row055 row055_w = true := by decide +kernel
def row056_w : Witness := ⟨[0, 0, 0, 3, 1, 2, 1, 3, 1, 3, 2, 3, 2, 3], 784, 264, [[1568, 0, 728, 112, 196, 196, 168, 252, 168, 252, 168, 252, 168, 252], [0, 1568, 728, 112, 196, 196, 168, 252, 168, 252, 168, 252, 168, 252], [112, 112, 840, 224, 308, 308, 280, 364, 280, 364, 280, 364, 280, 364], [728, 728, 672, 840, 140, 140, 112, 196, 112, 196, 112, 196, 112, 196], [196, 196, 140, 308, 1029, 147, 168, 301, 168, 301, 560, 203, 560, 203], [196, 196, 140, 308, 147, 1029, 560, 203, 560, 203, 168, 301, 168, 301], [252, 252, 196, 364, 203, 301, 1064, 147, 168, 371, 224, 357, 224, 357], [168, 168, 112, 280, 560, 168, 112, 1064, 560, 168, 336, 224, 336, 224], [252, 252, 196, 364, 203, 301, 168, 371, 1064, 147, 224, 357, 224, 357], [168, 168, 112, 280, 560, 168, 560, 168, 112, 1064, 336, 224, 336, 224], [252, 252, 196, 364, 301, 203, 224, 357, 224, 357, 1064, 147, 168, 371], [168, 168, 112, 280, 168, 560, 336, 224, 336, 224, 112, 1064, 560, 168], [252, 252, 196, 364, 301, 203, 224, 357, 224, 357, 168, 371, 1064, 147], [168, 168, 112, 280, 168, 560, 336, 224, 336, 224, 560, 168, 112, 1064]]⟩
theorem row056_inv : checkMatrix row056 row056_w = true := by decide +kernel
def row057_w : Witness := ⟨[0, 0, 0, 2, 1, 2, 1, 2, 1, 2, 1, 2], 1584, 583, [[3168, 0, 1452, 264, 396, 528, 396, 528, 396, 528, 396, 528], [0, 3168, 1452, 264, 396, 528, 396, 528, 396, 528, 396, 528], [264, 264, 1716, 528, 660, 792, 660, 792, 660, 792, 660, 792], [1452, 1452, 1320, 1716, 264, 396, 264, 396, 264, 396, 264, 396], [528, 528, 396, 792, 2220, 336, 492, 768, 492, 768, 492, 768], [396, 396, 264, 660, 360, 2220, 936, 492, 936, 492, 936, 492], [528, 528, 396, 792, 492, 768, 2220, 336, 492, 768, 492, 768], [396, 396, 264, 660, 936, 492, 360, 2220, 936, 492, 936, 492], [528, 528, 396, 792, 492, 768, 492, 768, 2220, 336, 492, 768], [396, 396, 264, 660, 936, 492, 936, 492, 360, 2220, 936, 492], [528, 528, 396, 792, 492, 768, 492, 768, 492, 768, 2220, 336], [396, 396, 264, 660, 936, 492, 936, 492, 936, 492, 360, 2220]]⟩
theorem row057_inv : checkMatrix row057 row057_w = true := by decide +kernel
def row058_w : Witness := ⟨[0, 1, 0, 2, 0, 2, 1, 3, 1, 3, 2, 2, 3, 3], 980, 285, [[910, 420, 140, 0, 140, 0, 630, 490, 630, 490, 35, 35, 525, 525], [420, 910, 630, 490, 630, 490, 140, 0, 140, 0, 525, 525, 35, 35], [490, 0, 1288, 364, 112, 756, 210, 70, 210, 70, 595, 595, 105, 105], [630, 140, 56, 1288, 644, 112, 350, 210, 350, 210, 245, 245, 245, 245], [490, 0, 112, 756, 1288, 364, 210, 70, 210, 70, 595, 595, 105, 105], [630, 140, 644, 112, 56, 1288, 350, 210, 350, 210, 245, 245, 245, 245], [0, 490, 210, 70, 210, 70, 1288, 364, 112, 756, 105, 105, 595, 595], [140, 630, 350, 210, 350, 210, 56, 1288, 644, 112, 245, 245, 245, 245], [0, 490, 210, 70, 210, 70, 112, 756, 1288, 364, 105, 105, 595, 595], [140, 630, 350, 210, 350, 210, 644, 112, 56, 1288, 245, 245, 245, 245], [525, 35, 245, 595, 245, 595, 245, 105, 245, 105, 1610, 140, 140, 140], [525, 35, 245, 595, 245, 595, 245, 105, 245, 105, 140, 1610, 140, 140], [35, 525, 245, 105, 245, 105, 245, 595, 245, 595, 140, 140, 1610, 140], [35, 525, 245, 105, 245, 105, 245, 595, 245, 595, 140, 140, 140, 1610]]⟩
theorem row058_inv : checkMatrix row058 row058_w = true := by decide +kernel
def row059_w : Witness := ⟨[0, 1, 0, 1, 0, 2, 1, 1, 2, 2, 2, 2], 360, 95, [[456, 108, 24, 252, 150, 0, 195, 195, 30, 30, 30, 30], [12, 456, 228, 24, 210, 60, 75, 75, 90, 90, 90, 90], [24, 252, 456, 108, 150, 0, 195, 195, 30, 30, 30, 30], [228, 24, 12, 456, 210, 60, 75, 75, 90, 90, 90, 90], [60, 0, 60, 0, 330, 180, 15, 15, 210, 210, 210, 210], [210, 150, 210, 150, 120, 330, 165, 165, 0, 0, 0, 0], [75, 195, 75, 195, 165, 15, 570, 30, 45, 45, 45, 45], [75, 195, 75, 195, 165, 15, 30, 570, 45, 45, 45, 45], [90, 30, 90, 30, 0, 210, 45, 45, 552, 72, 168, 168], [90, 30, 90, 30, 0, 210, 45, 45, 72, 552, 168, 168], [90, 30, 90, 30, 0, 210, 45, 45, 168, 168, 552, 72], [90, 30, 90, 30, 0, 210, 45, 45, 168, 168, 72, 552]]⟩
theorem row059_inv : checkMatrix row059 row059_w = true := by decide +kernel
def row060_w : Witness := ⟨[0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 4], 960, 285, [[1432, 88, 152, 728, 348, 336, 732, 144, 480, 60, 240, 120, 240, 120, 150, 150], [88, 1432, 728, 152, 732, 144, 348, 336, 480, 60, 240, 120, 240, 120, 150, 150], [152, 728, 1432, 88, 348, 336, 732, 144, 480, 60, 240, 120, 240, 120, 150, 150], [728, 152, 88, 1432, 732, 144, 348, 336, 480, 60, 240, 120, 240, 120, 150, 150], [144, 336, 144, 336, 1236, 72, 84, 648, 600, 180, 360, 240, 360, 240, 270, 270], [732, 348, 732, 348, 288, 1236, 672, 84, 420, 0, 180, 60, 180, 60, 90, 90], [336, 144, 336, 144, 84, 648, 1236, 72, 600, 180, 360, 240, 360, 240, 270, 270], [348, 732, 348, 732, 672, 84, 288, 1236, 420, 0, 180, 60, 180, 60, 90, 90], [60, 60, 60, 60, 0, 180, 0, 180, 900, 480, 660, 540, 660, 540, 570, 570], [480, 480, 480, 480, 420, 600, 420, 600, 360, 900, 120, 0, 120, 0, 30, 30], [120, 120, 120, 120, 60, 240, 60, 240, 0, 540, 1296, 408, 144, 792, 630, 630], [240, 240, 240, 240, 180, 360, 180, 360, 120, 660, 72, 1296, 648, 144, 270, 270], [120, 120, 120, 120, 60, 240, 60, 240, 0, 540, 144, 792, 1296, 408, 630, 630], [240, 240, 240, 240, 180, 360, 180, 360, 120, 660, 648, 144, 72, 1296, 270, 270], [150, 150, 150, 150, 90, 270, 90, 270, 30, 570, 270, 630, 270, 630, 1620, 180], [150, 150, 150, 150, 90, 270, 90, 270, 30, 570, 270, 630, 270, 630, 180, 1620]]⟩
theorem row060_inv : checkMatrix row060 row060_w = true := by decide +kernel
def row061_w : Witness := ⟨[0, 0, 0, 1, 0, 2, 1, 1, 1, 2, 2, 2], 144, 35, [[216, 0, 66, 18, 66, 18, 30, 30, 30, 30, 30, 30], [0, 216, 66, 18, 66, 18, 30, 30, 30, 30, 30, 30], [18, 18, 156, 36, 12, 36, 66, 66, 84, 12, 30, 30], [66, 66, 36, 156, 84, 12, 18, 18, 12, 36, 30, 30], [18, 18, 12, 36, 156, 36, 30, 30, 12, 84, 66, 66], [66, 66, 84, 12, 36, 156, 30, 30, 36, 12, 18, 18], [30, 30, 18, 66, 30, 30, 216, 0, 66, 18, 30, 30], [30, 30, 18, 66, 30, 30, 0, 216, 66, 18, 30, 30], [30, 30, 36, 12, 12, 84, 18, 18, 156, 36, 66, 66], [30, 30, 12, 84, 36, 12, 66, 66, 36, 156, 18, 18], [30, 30, 30, 30, 18, 66, 30, 30, 18, 66, 216, 0], [30, 30, 30, 30, 18, 66, 30, 30, 18, 66, 0, 216]]⟩
theorem row061_inv : checkMatrix row061 row061_w = true := by decide +kernel
def row062_w : Witness := ⟨[0, 2, 0, 2, 0, 2, 1, 2, 1, 3, 1, 3, 3, 3], 980, 275, [[1414, 112, 238, 504, 238, 504, 70, 560, 280, 140, 280, 140, 175, 175], [168, 1414, 756, 238, 756, 238, 0, 490, 210, 70, 210, 70, 105, 105], [238, 504, 1414, 112, 238, 504, 70, 560, 280, 140, 280, 140, 175, 175], [756, 238, 168, 1414, 756, 238, 0, 490, 210, 70, 210, 70, 105, 105], [238, 504, 238, 504, 1414, 112, 70, 560, 280, 140, 280, 140, 175, 175], [756, 238, 756, 238, 168, 1414, 0, 490, 210, 70, 210, 70, 105, 105], [490, 560, 490, 560, 490, 560, 910, 420, 140, 0, 140, 0, 35, 35], [0, 70, 0, 70, 0, 70, 420, 910, 630, 490, 630, 490, 525, 525], [70, 140, 70, 140, 70, 140, 490, 0, 1288, 364, 112, 756, 595, 595], [210, 280, 210, 280, 210, 280, 630, 140, 56, 1288, 644, 112, 245, 245], [70, 140, 70, 140, 70, 140, 490, 0, 112, 756, 1288, 364, 595, 595], [210, 280, 210, 280, 210, 280, 630, 140, 644, 112, 56, 1288, 245, 245], [105, 175, 105, 175, 105, 175, 525, 35, 245, 595, 245, 595, 1610, 140], [105, 175, 105, 175, 105, 175, 525, 35, 245, 595, 245, 595, 140, 1610]]⟩
theorem row062_inv : checkMatrix row062 row062_w = true := by decide +kernel
def row063_w : Witness := ⟨[0, 0, 0, 1, 0, 1, 1, 2, 1, 2, 2, 2], 144, 31, [[216, 0, 66, 18, 66, 18, 36, 12, 36, 12, 18, 18], [0, 216, 66, 18, 66, 18, 36, 12, 36, 12, 18, 18], [18, 18, 165, 9, 3, 63, 54, 30, 54, 30, 36, 36], [66, 66, 33, 165, 87, 3, 30, 6, 30, 6, 12, 12], [18, 18, 3, 63, 165, 9, 54, 30, 54, 30, 36, 36], [66, 66, 87, 3, 33, 165, 30, 6, 30, 6, 12, 12], [12, 12, 6, 30, 6, 30, 165, 33, 3, 87, 66, 66], [36, 36, 30, 54, 30, 54, 9, 165, 63, 3, 18, 18], [12, 12, 6, 30, 6, 30, 3, 87, 165, 33, 66, 66], [36, 36, 30, 54, 30, 54, 63, 3, 9, 165, 18, 18], [18, 18, 12, 36, 12, 36, 18, 66, 18, 66, 216, 0], [18, 18, 12, 36, 12, 36, 18, 66, 18, 66, 0, 216]]⟩
theorem row063_inv : checkMatrix row063 row063_w = true := by decide +kernel
def row064_w : Witness := ⟨[0, 0, 0, 0, 0, 1, 1, 1, 1, 1], 300, 69, [[440, 40, 120, 120, 150, 0, 30, 30, 30, 30], [40, 440, 120, 120, 150, 0, 30, 30, 30, 30], [120, 120, 440, 40, 150, 0, 30, 30, 30, 30], [120, 120, 40, 440, 150, 0, 30, 30, 30, 30], [0, 0, 0, 0, 270, 120, 150, 150, 150, 150], [150, 150, 150, 150, 120, 270, 0, 0, 0, 0], [30, 30, 30, 30, 0, 150, 440, 40, 120, 120], [30, 30, 30, 30, 0, 150, 40, 440, 120, 120], [30, 30, 30, 30, 0, 150, 120, 120, 440, 40], [30, 30, 30, 30, 0, 150, 120, 120, 40, 440]]⟩
theorem row064_inv : checkMatrix row064 row064_w = true := by decide +kernel
def row065_w : Witness := ⟨[0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 3, 3, 3], 2940, 795, [[4228, 112, 308, 2072, 882, 924, 2058, 336, 1260, 210, 420, 420, 420, 420], [112, 4228, 2072, 308, 2058, 336, 882, 924, 1260, 210, 420, 420, 420, 420], [308, 2072, 4228, 112, 882, 924, 2058, 336, 1260, 210, 420, 420, 420, 420], [2072, 308, 112, 4228, 2058, 336, 882, 924, 1260, 210, 420, 420, 420, 420], [336, 924, 336, 924, 3654, 168, 126, 1932, 1680, 630, 840, 840, 840, 840], [2058, 882, 2058, 882, 672, 3654, 1848, 126, 1050, 0, 210, 210, 210, 210], [924, 336, 924, 336, 126, 1932, 3654, 168, 1680, 630, 840, 840, 840, 840], [882, 2058, 882, 2058, 1848, 126, 672, 3654, 1050, 0, 210, 210, 210, 210], [210, 210, 210, 210, 0, 630, 0, 630, 2730, 1680, 1890, 1890, 1890, 1890], [1260, 1260, 1260, 1260, 1050, 1680, 1050, 1680, 840, 2730, 0, 0, 0, 0], [420, 420, 420, 420, 210, 840, 210, 840, 0, 1890, 4648, 728, 1512, 1512], [420, 420, 420, 420, 210, 840, 210, 840, 0, 1890, 728, 4648, 1512, 1512], [420, 420, 420, 420, 210, 840, 210, 840, 0, 1890, 1512, 1512, 4648, 728], [420, 420, 420, 420, 210, 840, 210, 840, 0, 1890, 1512, 1512, 728, 4648]]⟩
theorem row065_inv : checkMatrix row065 row065_w = true := by decide +kernel
def row066_w : Witness := ⟨[0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 5, 4, 5], 180, 55, [[276, 24, 36, 144, 74, 68, 146, 32, 100, 10, 50, 20, 50, 20, 30, 30, 30, 30], [24, 276, 144, 36, 146, 32, 74, 68, 100, 10, 50, 20, 50, 20, 30, 30, 30, 30], [36, 144, 276, 24, 74, 68, 146, 32, 100, 10, 50, 20, 50, 20, 30, 30, 30, 30], [144, 36, 24, 276, 146, 32, 74, 68, 100, 10, 50, 20, 50, 20, 30, 30, 30, 30], [32, 68, 32, 68, 238, 16, 22, 124, 120, 30, 70, 40, 70, 40, 50, 50, 50, 50], [146, 74, 146, 74, 64, 238, 136, 22, 90, 0, 40, 10, 40, 10, 20, 20, 20, 20], [68, 32, 68, 32, 22, 124, 238, 16, 120, 30, 70, 40, 70, 40, 50, 50, 50, 50], [74, 146, 74, 146, 136, 22, 64, 238, 90, 0, 40, 10, 40, 10, 20, 20, 20, 20], [10, 10, 10, 10, 0, 30, 0, 30, 170, 80, 120, 90, 120, 90, 100, 100, 100, 100], [100, 100, 100, 100, 90, 120, 90, 120, 80, 170, 30, 0, 30, 0, 10, 10, 10, 10], [20, 20, 20, 20, 10, 40, 10, 40, 0, 90, 238, 64, 22, 136, 146, 74, 146, 74], [50, 50, 50, 50, 40, 70, 40, 70, 30, 120, 16, 238, 124, 22, 32, 68, 32, 68], [20, 20, 20, 20, 10, 40, 10, 40, 0, 90, 22, 136, 238, 64, 74, 146, 74, 146], [50, 50, 50, 50, 40, 70, 40, 70, 30, 120, 124, 22, 16, 238, 68, 32, 68, 32], [30, 30, 30, 30, 20, 50, 20, 50, 10, 100, 68, 74, 32, 146, 276, 24, 36, 144], [30, 30, 30, 30, 20, 50, 20, 50, 10, 100, 32, 146, 68, 74, 24, 276, 144, 36], [30, 30, 30, 30, 20, 50, 20, 50, 10, 100, 68, 74, 32, 146, 36, 144, 276, 24], [30, 30, 30, 30, 20, 50, 20, 50, 10, 100, 32, 146, 68, 74, 144, 36, 24, 276]]⟩
theorem row066_inv : checkMatrix row066 row066_w = true := by decide +kernel
end Kemeny.Bounds
end InvPart3Source
noncomputable section SmallPart3Source
namespace Kemeny.Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem row045_small : (shortMax row045 && shortMin row045) = true := by decide +kernel
theorem row046_small : (shortMax row046 && shortMin row046) = true := by decide +kernel
theorem row047_small : (shortMax row047 && shortMin row047) = true := by decide +kernel
theorem row048_small : (shortMax row048 && shortMin row048) = true := by decide +kernel
theorem row049_small : (shortMax row049 && shortMin row049) = true := by decide +kernel
theorem row050_small : (shortMax row050 && shortMin row050) = true := by decide +kernel
theorem row051_small : (shortMax row051 && shortMin row051) = true := by decide +kernel
theorem row052_small : (shortMax row052 && shortMin row052) = true := by decide +kernel
theorem row053_small : (shortMax row053 && shortMin row053) = true := by decide +kernel
theorem row054_small : (shortMax row054 && shortMin row054) = true := by decide +kernel
theorem row055_small : (shortMax row055 && shortMin row055) = true := by decide +kernel
theorem row056_small : (shortMax row056 && shortMin row056) = true := by decide +kernel
theorem row057_small : (shortMax row057 && shortMin row057) = true := by decide +kernel
theorem row058_small : (shortMax row058 && shortMin row058) = true := by decide +kernel
theorem row059_small : (shortMax row059 && shortMin row059) = true := by decide +kernel
theorem row060_small : (shortMax row060 && shortMin row060) = true := by decide +kernel
theorem row061_small : (shortMax row061 && shortMin row061) = true := by decide +kernel
theorem row062_small : (shortMax row062 && shortMin row062) = true := by decide +kernel
theorem row063_small : (shortMax row063 && shortMin row063) = true := by decide +kernel
theorem row064_small : (shortMax row064 && shortMin row064) = true := by decide +kernel
theorem row065_small : (shortMax row065 && shortMin row065) = true := by decide +kernel
theorem row066_small : (shortMax row066 && shortMin row066) = true := by decide +kernel
end Kemeny.Bounds
end SmallPart3Source
noncomputable section BoundPart4Source
namespace Kemeny.Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def row067 : Row := ⟨101020312132233, [1, 1, 1, 1, 1, 3, 3], [[100, 108, 108, 108, 108, 135, 135], [108, 88, 104, 104, 108, 123, 133], [108, 104, 88, 108, 104, 133, 123], [108, 104, 108, 88, 104, 123, 133], [108, 108, 104, 104, 88, 133, 123], [135, 123, 133, 123, 133, 120, 160], [135, 133, 123, 133, 123, 160, 120]], 30, [0, 0, 0, 0, 0, 1, 1], 280, 212⟩
theorem row067_ok : check row067 = true := by decide +kernel
def row068 : Row := ⟨101010213222333, [1, 2, 1, 1, 3, 1, 3], [[22, 24, 22, 22, 29, 24, 29], [24, 22, 22, 22, 29, 24, 29], [22, 22, 16, 20, 24, 20, 26], [22, 22, 20, 16, 26, 20, 24], [29, 29, 24, 26, 24, 24, 31], [24, 24, 20, 20, 24, 16, 24], [29, 29, 26, 24, 31, 24, 24]], 6, [1, 1, 0, 0, 4, 0, 4], 278, 212⟩
theorem row068_ok : check row068 = true := by decide +kernel
def row069 : Row := ⟨1010101122222, [1, 2, 2, 1, 3, 3], [[54, 60, 60, 54, 80, 80], [60, 54, 60, 54, 80, 80], [60, 60, 54, 54, 80, 80], [54, 54, 54, 30, 56, 56], [80, 80, 80, 56, 55, 64], [80, 80, 80, 56, 64, 55]], 15, [41, 41, 41, 0, 66, 66], 17694, 7320⟩
theorem row069_ok : check row069 = true := by decide +kernel
def row070 : Row := ⟨10101021224343434, [1, 2, 1, 1, 1, 1, 2, 2], [[57, 62, 59, 59, 56, 80, 80, 80], [62, 57, 59, 59, 56, 80, 80, 80], [59, 59, 48, 54, 48, 72, 72, 72], [59, 59, 54, 48, 48, 72, 72, 72], [56, 56, 48, 48, 30, 54, 54, 54], [80, 80, 72, 72, 54, 54, 60, 60], [80, 80, 72, 72, 54, 60, 54, 60], [80, 80, 72, 72, 54, 60, 60, 54]], 15, [66, 66, 0, 0, 0, 41, 41, 41], 17694, 11520⟩
theorem row070_ok : check row070 = true := by decide +kernel
def row071 : Row := ⟨101010212232333, [1, 2, 1, 1, 1, 2, 3], [[90, 98, 92, 92, 104, 104, 125], [98, 90, 92, 92, 104, 104, 125], [92, 92, 72, 84, 90, 90, 111], [92, 92, 84, 72, 90, 90, 111], [104, 104, 90, 90, 72, 84, 99], [104, 104, 90, 90, 84, 72, 99], [125, 125, 111, 111, 99, 99, 96]], 24, [29, 29, 0, 0, 0, 0, 62], 13202, 10128⟩
theorem row071_ok : check row071 = true := by decide +kernel
def row072 : Row := ⟨102020213131323, [1, 2, 2, 1, 2, 2, 1], [[18, 20, 20, 26, 26, 26, 18], [20, 18, 20, 26, 26, 26, 18], [20, 20, 18, 26, 26, 26, 18], [26, 26, 26, 18, 20, 20, 18], [26, 26, 26, 20, 18, 20, 18], [26, 26, 26, 20, 20, 18, 18], [18, 18, 18, 18, 18, 18, 10]], 5, [1, 1, 1, 1, 1, 1, 0], 136, 56⟩
theorem row072_ok : check row072 = true := by decide +kernel
def row073 : Row := ⟨10101021323243444, [1, 2, 1, 1, 1, 1, 1, 3], [[112, 122, 114, 114, 126, 124, 124, 151], [122, 112, 114, 114, 126, 124, 124, 151], [114, 114, 88, 104, 108, 104, 108, 133], [114, 114, 104, 88, 108, 108, 104, 133], [126, 126, 108, 108, 100, 108, 108, 135], [124, 124, 104, 108, 108, 88, 104, 123], [124, 124, 108, 104, 108, 104, 88, 123], [151, 151, 133, 133, 135, 123, 123, 120]], 30, [31, 31, 0, 0, 0, 0, 0, 68], 17522, 12580⟩
theorem row073_ok : check row073 = true := by decide +kernel
def row074 : Row := ⟨10101021423233444, [1, 2, 1, 1, 1, 2, 1, 3], [[22, 24, 22, 22, 27, 27, 24, 29], [24, 22, 22, 22, 27, 27, 24, 29], [22, 22, 16, 20, 22, 22, 20, 26], [22, 22, 20, 16, 24, 24, 20, 24], [27, 27, 22, 24, 22, 24, 22, 29], [27, 27, 22, 24, 24, 22, 22, 29], [24, 24, 20, 20, 22, 22, 16, 24], [29, 29, 26, 24, 29, 29, 24, 24]], 6, [5, 5, 0, 0, 5, 5, 0, 16], 964, 696⟩
theorem row074_ok : check row074 = true := by decide +kernel
def row075 : Row := ⟨10001011111, [3, 1, 2, 3, 3], [[336, 342, 342, 413, 413], [342, 240, 288, 335, 335], [342, 288, 240, 335, 335], [413, 335, 335, 294, 350], [413, 335, 335, 350, 294]], 84, [26, 0, 0, 11, 11], 17822, 9360⟩
theorem row075_ok : check row075 = true := by decide +kernel
def row076 : Row := ⟨1010202111222, [1, 1, 2, 3, 1, 3], [[952, 1196, 1196, 1365, 1148, 1372], [1196, 1102, 1246, 1539, 1252, 1392], [1196, 1246, 1102, 1539, 1252, 1392], [1365, 1539, 1539, 1344, 1365, 1673], [1148, 1252, 1252, 1365, 952, 1344], [1372, 1392, 1392, 1673, 1344, 1232]], 336, [0, 0, 0, 63, 0, 47], 163303, 59460⟩
theorem row076_ok : check row076 = true := by decide +kernel
def row077 : Row := ⟨10101041423232434, [1, 2, 1, 1, 1, 2, 1, 1], [[45, 49, 46, 46, 59, 59, 52, 52], [49, 45, 46, 46, 59, 59, 52, 52], [46, 46, 36, 42, 52, 52, 45, 45], [46, 46, 42, 36, 52, 52, 45, 45], [59, 59, 52, 52, 45, 49, 46, 46], [59, 59, 52, 52, 49, 45, 46, 46], [52, 52, 45, 45, 46, 46, 36, 42], [52, 52, 45, 45, 46, 46, 42, 36]], 12, [1, 1, 0, 0, 1, 1, 0, 0], 212, 128⟩
theorem row077_ok : check row077 = true := by decide +kernel
def row078 : Row := ⟨1020202111212, [1, 2, 2, 3, 1, 2], [[264, 297, 297, 374, 304, 304], [297, 264, 297, 374, 304, 304], [297, 297, 264, 374, 304, 304], [374, 374, 374, 308, 315, 315], [304, 304, 304, 315, 224, 266], [304, 304, 304, 315, 266, 224]], 77, [1, 1, 1, 4, 0, 0], 2354, 1092⟩
theorem row078_ok : check row078 = true := by decide +kernel
def row079 : Row := ⟨101020212132333, [1, 1, 2, 1, 1, 1, 3], [[850, 1008, 1008, 980, 940, 980, 1205], [1008, 928, 1034, 1048, 1028, 1018, 1268], [1008, 1034, 928, 1048, 1028, 1018, 1268], [980, 1048, 1048, 880, 950, 980, 1210], [940, 1028, 1028, 950, 760, 910, 1080], [980, 1018, 1018, 980, 910, 760, 1080], [1205, 1268, 1268, 1210, 1080, 1080, 1060]], 265, [0, 104, 104, 0, 0, 0, 287], 567964, 211230⟩
theorem row079_ok : check row079 = true := by decide +kernel
def row080 : Row := ⟨1010102132324354545, [1, 2, 1, 1, 1, 1, 1, 1, 2], [[56, 61, 57, 57, 63, 62, 62, 71, 71], [61, 56, 57, 57, 63, 62, 62, 71, 71], [57, 57, 44, 52, 54, 52, 54, 62, 62], [57, 57, 52, 44, 54, 54, 52, 62, 62], [63, 63, 54, 54, 50, 54, 54, 63, 63], [62, 62, 52, 54, 54, 44, 52, 57, 57], [62, 62, 54, 52, 54, 52, 44, 57, 57], [71, 71, 62, 62, 63, 57, 57, 56, 61], [71, 71, 62, 62, 63, 57, 57, 61, 56]], 15, [1, 1, 0, 0, 0, 0, 0, 1, 1], 259, 182⟩
theorem row080_ok : check row080 = true := by decide +kernel
def row081 : Row := ⟨1000102121212, [3, 1, 1, 1, 2, 2], [[56, 57, 57, 66, 66, 66], [57, 40, 48, 53, 53, 53], [57, 48, 40, 53, 53, 53], [66, 53, 53, 48, 55, 55], [66, 53, 53, 55, 48, 55], [66, 53, 53, 55, 55, 48]], 14, [4, 0, 0, 1, 1, 1], 422, 140⟩
theorem row081_ok : check row081 = true := by decide +kernel
def row082 : Row := ⟨10102031213243444, [1, 1, 1, 1, 1, 1, 1, 3], [[588, 646, 646, 646, 646, 642, 642, 798], [646, 561, 637, 631, 651, 604, 628, 772], [646, 637, 561, 651, 631, 628, 604, 772], [646, 631, 651, 561, 637, 604, 628, 772], [646, 651, 631, 637, 561, 628, 604, 772], [642, 604, 628, 604, 628, 480, 576, 684], [642, 628, 604, 628, 604, 576, 480, 684], [798, 772, 772, 772, 772, 684, 684, 672]], 168, [156, 11, 11, 11, 11, 0, 0, 304], 362744, 110208⟩
theorem row082_ok : check row082 = true := by decide +kernel
def row083 : Row := ⟨102020312121333, [1, 2, 1, 1, 2, 1, 3], [[68, 76, 72, 80, 80, 76, 93], [76, 68, 72, 80, 80, 76, 93], [72, 72, 56, 76, 76, 68, 81], [80, 80, 76, 68, 76, 72, 93], [80, 80, 76, 76, 68, 72, 93], [76, 76, 68, 72, 72, 56, 81], [93, 93, 81, 93, 93, 81, 80]], 20, [13, 13, 0, 13, 13, 0, 68], 10276, 3680⟩
theorem row083_ok : check row083 = true := by decide +kernel
def row084 : Row := ⟨1010102132424353545, [1, 2, 1, 1, 1, 2, 1, 2, 1], [[22, 24, 22, 22, 27, 27, 27, 27, 24], [24, 22, 22, 22, 27, 27, 27, 27, 24], [22, 22, 16, 20, 22, 22, 24, 24, 20], [22, 22, 20, 16, 24, 24, 22, 22, 20], [27, 27, 22, 24, 22, 24, 27, 27, 22], [27, 27, 22, 24, 24, 22, 27, 27, 22], [27, 27, 24, 22, 27, 27, 22, 24, 22], [27, 27, 24, 22, 27, 27, 24, 22, 22], [24, 24, 20, 20, 22, 22, 22, 22, 16]], 6, [1, 1, 0, 0, 1, 1, 1, 1, 0], 154, 108⟩
theorem row084_ok : check row084 = true := by decide +kernel
def row085 : Row := ⟨1010102122222, [1, 2, 1, 1, 3, 3], [[312, 340, 316, 316, 387, 387], [340, 312, 316, 316, 387, 387], [316, 316, 240, 288, 335, 335], [316, 316, 288, 240, 335, 335], [387, 387, 335, 335, 294, 350], [387, 387, 335, 335, 350, 294]], 84, [65, 65, 0, 0, 61, 61], 89594, 30576⟩
theorem row085_ok : check row085 = true := by decide +kernel
def row086 : Row := ⟨101010213232333, [1, 2, 1, 1, 1, 2, 3], [[623, 679, 630, 630, 717, 717, 784], [679, 623, 630, 630, 717, 717, 784], [630, 630, 476, 574, 598, 598, 686], [630, 630, 574, 476, 626, 626, 672], [717, 717, 598, 626, 551, 623, 696], [717, 717, 598, 626, 623, 551, 696], [784, 784, 686, 672, 696, 696, 616]], 168, [12, 12, 0, 0, 0, 0, 19], 30520, 10524⟩
theorem row086_ok : check row086 = true := by decide +kernel
def row087 : Row := ⟨101010313232323, [1, 2, 1, 1, 1, 2, 2], [[861, 938, 875, 875, 1052, 1052, 1052], [938, 861, 875, 875, 1052, 1052, 1052], [875, 875, 672, 798, 912, 912, 912], [875, 875, 798, 672, 912, 912, 912], [1052, 1052, 912, 912, 792, 891, 891], [1052, 1052, 912, 912, 891, 792, 891], [1052, 1052, 912, 912, 891, 891, 792]], 231, [582, 582, 0, 0, 305, 305, 305], 2009598, 626472⟩
theorem row087_ok : check row087 = true := by decide +kernel
def row088 : Row := ⟨10001010111, [3, 1, 2, 2, 3], [[165, 184, 184, 184, 210], [184, 140, 167, 167, 184], [184, 167, 140, 167, 184], [184, 167, 167, 140, 184], [210, 184, 184, 184, 165]], 45, [1, 0, 0, 0, 1], 375, 70⟩
theorem row088_ok : check row088 = true := by decide +kernel
end Kemeny.Bounds
end BoundPart4Source
noncomputable section InvPart4Source
namespace Kemeny.Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def row067_w : Witness := ⟨[0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 2, 3, 3], 2940, 680, [[3535, 105, 245, 805, 245, 805, 1715, 315, 1715, 315, 665, 665, 665, 665], [105, 3535, 1715, 315, 1715, 315, 245, 805, 245, 805, 665, 665, 665, 665], [315, 805, 3297, 721, 553, 329, 63, 1799, 847, 231, 1365, 1365, 385, 385], [1715, 245, 189, 3297, 1561, 553, 1071, 63, 679, 847, 315, 315, 805, 805], [315, 805, 553, 329, 3297, 721, 847, 231, 63, 1799, 385, 385, 1365, 1365], [1715, 245, 1561, 553, 189, 3297, 679, 847, 1071, 63, 805, 805, 315, 315], [805, 315, 63, 1799, 847, 231, 3297, 721, 553, 329, 1365, 1365, 385, 385], [245, 1715, 1071, 63, 679, 847, 189, 3297, 1561, 553, 315, 315, 805, 805], [805, 315, 847, 231, 63, 1799, 553, 329, 3297, 721, 385, 385, 1365, 1365], [245, 1715, 679, 847, 1071, 63, 1561, 553, 189, 3297, 805, 805, 315, 315], [665, 665, 315, 1365, 805, 385, 315, 1365, 805, 385, 4410, 0, 490, 490], [665, 665, 315, 1365, 805, 385, 315, 1365, 805, 385, 0, 4410, 490, 490], [665, 665, 805, 385, 315, 1365, 805, 385, 315, 1365, 490, 490, 4410, 0], [665, 665, 805, 385, 315, 1365, 805, 385, 315, 1365, 490, 490, 0, 4410]]⟩
theorem row067_inv : checkMatrix row067 row067_w = true := by decide +kernel
def row068_w : Witness := ⟨[0, 1, 0, 1, 0, 2, 1, 3, 2, 2, 2, 3, 3, 3], 1176, 288, [[1568, 0, 0, 784, 308, 168, 700, 168, 203, 203, 154, 350, 301, 301], [0, 1568, 784, 0, 700, 168, 308, 168, 301, 301, 350, 154, 203, 203], [0, 784, 1568, 0, 308, 168, 700, 168, 203, 203, 154, 350, 301, 301], [784, 0, 0, 1568, 700, 168, 308, 168, 301, 301, 350, 154, 203, 203], [168, 168, 168, 168, 1260, 336, 84, 336, 567, 567, 714, 126, 273, 273], [700, 308, 700, 308, 224, 1260, 616, 84, 119, 119, 70, 266, 217, 217], [168, 168, 168, 168, 84, 336, 1260, 336, 273, 273, 126, 714, 567, 567], [308, 700, 308, 700, 616, 84, 224, 1260, 217, 217, 266, 70, 119, 119], [301, 203, 301, 203, 119, 567, 217, 273, 1778, 14, 553, 161, 259, 259], [301, 203, 301, 203, 119, 567, 217, 273, 14, 1778, 553, 161, 259, 259], [154, 350, 154, 350, 266, 126, 70, 714, 161, 161, 1288, 308, 553, 553], [350, 154, 350, 154, 70, 714, 266, 126, 553, 553, 308, 1288, 161, 161], [203, 301, 203, 301, 217, 273, 119, 567, 259, 259, 161, 553, 1778, 14], [203, 301, 203, 301, 217, 273, 119, 567, 259, 259, 161, 553, 14, 1778]]⟩
theorem row068_inv : checkMatrix row068 row068_w = true := by decide +kernel
def row069_w : Witness := ⟨[0, 1, 0, 1, 0, 1, 1, 2, 2, 2, 2, 2], 60, 15, [[83, 4, 11, 28, 11, 28, 30, 5, 10, 10, 10, 10], [6, 83, 42, 11, 42, 11, 25, 0, 5, 5, 5, 5], [11, 28, 83, 4, 11, 28, 30, 5, 10, 10, 10, 10], [42, 11, 6, 83, 42, 11, 25, 0, 5, 5, 5, 5], [11, 28, 11, 28, 83, 4, 30, 5, 10, 10, 10, 10], [42, 11, 42, 11, 6, 83, 25, 0, 5, 5, 5, 5], [0, 5, 0, 5, 0, 5, 55, 30, 35, 35, 35, 35], [25, 30, 25, 30, 25, 30, 20, 55, 0, 0, 0, 0], [5, 10, 5, 10, 5, 10, 0, 35, 92, 12, 28, 28], [5, 10, 5, 10, 5, 10, 0, 35, 12, 92, 28, 28], [5, 10, 5, 10, 5, 10, 0, 35, 28, 28, 92, 12], [5, 10, 5, 10, 5, 10, 0, 35, 28, 28, 12, 92]]⟩
theorem row069_inv : checkMatrix row069 row069_w = true := by decide +kernel
def row070_w : Witness := ⟨[0, 1, 0, 1, 0, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4], 1920, 555, [[2864, 176, 304, 1456, 696, 672, 1464, 288, 960, 120, 240, 360, 240, 360, 240, 360], [176, 2864, 1456, 304, 1464, 288, 696, 672, 960, 120, 240, 360, 240, 360, 240, 360], [304, 1456, 2864, 176, 696, 672, 1464, 288, 960, 120, 240, 360, 240, 360, 240, 360], [1456, 304, 176, 2864, 1464, 288, 696, 672, 960, 120, 240, 360, 240, 360, 240, 360], [288, 672, 288, 672, 2472, 144, 168, 1296, 1200, 360, 480, 600, 480, 600, 480, 600], [1464, 696, 1464, 696, 576, 2472, 1344, 168, 840, 0, 120, 240, 120, 240, 120, 240], [672, 288, 672, 288, 168, 1296, 2472, 144, 1200, 360, 480, 600, 480, 600, 480, 600], [696, 1464, 696, 1464, 1344, 168, 576, 2472, 840, 0, 120, 240, 120, 240, 120, 240], [120, 120, 120, 120, 0, 360, 0, 360, 1800, 960, 1080, 1200, 1080, 1200, 1080, 1200], [960, 960, 960, 960, 840, 1200, 840, 1200, 720, 1800, 0, 120, 0, 120, 0, 120], [360, 360, 360, 360, 240, 600, 240, 600, 120, 1200, 2856, 288, 552, 1056, 552, 1056], [240, 240, 240, 240, 120, 480, 120, 480, 0, 1080, 432, 2856, 1584, 552, 1584, 552], [360, 360, 360, 360, 240, 600, 240, 600, 120, 1200, 552, 1056, 2856, 288, 552, 1056], [240, 240, 240, 240, 120, 480, 120, 480, 0, 1080, 1584, 552, 432, 2856, 1584, 552], [360, 360, 360, 360, 240, 600, 240, 600, 120, 1200, 552, 1056, 552, 1056, 2856, 288], [240, 240, 240, 240, 120, 480, 120, 480, 0, 1080, 1584, 552, 1584, 552, 432, 2856]]⟩
theorem row070_inv : checkMatrix row070 row070_w = true := by decide +kernel
def row071_w : Witness := ⟨[0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 2, 3, 3, 3], 2352, 577, [[3234, 0, 98, 1568, 616, 532, 1498, 238, 637, 301, 637, 301, 385, 385], [0, 3234, 1568, 98, 1498, 238, 616, 532, 637, 301, 637, 301, 385, 385], [98, 1568, 3234, 0, 616, 532, 1498, 238, 637, 301, 637, 301, 385, 385], [1568, 98, 0, 3234, 1498, 238, 616, 532, 637, 301, 637, 301, 385, 385], [238, 532, 238, 532, 2716, 280, 70, 1162, 973, 637, 973, 637, 721, 721], [1498, 616, 1498, 616, 448, 2716, 1330, 70, 469, 133, 469, 133, 217, 217], [532, 238, 532, 238, 70, 1162, 2716, 280, 973, 637, 973, 637, 721, 721], [616, 1498, 616, 1498, 1330, 70, 448, 2716, 469, 133, 469, 133, 217, 217], [301, 301, 301, 301, 133, 637, 133, 637, 2800, 700, 154, 1582, 1225, 1225], [637, 637, 637, 637, 469, 973, 469, 973, 196, 2800, 1078, 154, 385, 385], [301, 301, 301, 301, 133, 637, 133, 637, 154, 1582, 2800, 700, 1225, 1225], [637, 637, 637, 637, 469, 973, 469, 973, 1078, 154, 196, 2800, 385, 385], [385, 385, 385, 385, 217, 721, 217, 721, 385, 1225, 385, 1225, 3661, 133], [385, 385, 385, 385, 217, 721, 217, 721, 385, 1225, 385, 1225, 133, 3661]]⟩
theorem row071_inv : checkMatrix row071 row071_w = true := by decide +kernel
def row072_w : Witness := ⟨[0, 2, 0, 2, 0, 2, 1, 3, 1, 3, 1, 3, 2, 3], 980, 265, [[1414, 112, 238, 504, 238, 504, 140, 210, 140, 210, 140, 210, 560, 70], [168, 1414, 756, 238, 756, 238, 70, 140, 70, 140, 70, 140, 490, 0], [238, 504, 1414, 112, 238, 504, 140, 210, 140, 210, 140, 210, 560, 70], [756, 238, 168, 1414, 756, 238, 70, 140, 70, 140, 70, 140, 490, 0], [238, 504, 238, 504, 1414, 112, 140, 210, 140, 210, 140, 210, 560, 70], [756, 238, 756, 238, 168, 1414, 70, 140, 70, 140, 70, 140, 490, 0], [140, 210, 140, 210, 140, 210, 1414, 112, 238, 504, 238, 504, 70, 560], [70, 140, 70, 140, 70, 140, 168, 1414, 756, 238, 756, 238, 0, 490], [140, 210, 140, 210, 140, 210, 238, 504, 1414, 112, 238, 504, 70, 560], [70, 140, 70, 140, 70, 140, 756, 238, 168, 1414, 756, 238, 0, 490], [140, 210, 140, 210, 140, 210, 238, 504, 238, 504, 1414, 112, 70, 560], [70, 140, 70, 140, 70, 140, 756, 238, 756, 238, 168, 1414, 0, 490], [0, 70, 0, 70, 0, 70, 490, 560, 490, 560, 490, 560, 910, 420], [490, 560, 490, 560, 490, 560, 0, 70, 0, 70, 0, 70, 420, 910]]⟩
theorem row072_inv : checkMatrix row072 row072_w = true := by decide +kernel
def row073_w : Witness := ⟨[0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 4], 3840, 969, [[5248, 0, 128, 2560, 1040, 736, 2448, 352, 624, 1264, 912, 688, 1296, 560, 744, 744], [0, 5248, 2560, 128, 2448, 352, 1040, 736, 1264, 624, 1296, 560, 912, 688, 744, 744], [128, 2560, 5248, 0, 1040, 736, 2448, 352, 624, 1264, 912, 688, 1296, 560, 744, 744], [2560, 128, 0, 5248, 2448, 352, 1040, 736, 1264, 624, 1296, 560, 912, 688, 744, 744], [352, 736, 352, 736, 4336, 448, 112, 1600, 2384, 464, 2160, 912, 1008, 1296, 1224, 1224], [2448, 1040, 2448, 1040, 800, 4336, 2208, 112, 384, 1024, 672, 448, 1056, 320, 504, 504], [736, 352, 736, 352, 112, 1600, 4336, 448, 464, 2384, 1008, 1296, 2160, 912, 1224, 1224], [1040, 2448, 1040, 2448, 2208, 112, 800, 4336, 1024, 384, 1056, 320, 672, 448, 504, 504], [624, 1264, 624, 1264, 1024, 464, 384, 2384, 4704, 224, 384, 1184, 2304, 544, 984, 984], [1264, 624, 1264, 624, 384, 2384, 1024, 464, 224, 4704, 2304, 544, 384, 1184, 984, 984], [560, 688, 560, 688, 448, 912, 320, 1296, 544, 1184, 4416, 1120, 192, 2528, 1944, 1944], [1296, 912, 1296, 912, 672, 2160, 1056, 1008, 2304, 384, 288, 4416, 1440, 192, 504, 504], [688, 560, 688, 560, 320, 1296, 448, 912, 1184, 544, 192, 2528, 4416, 1120, 1944, 1944], [912, 1296, 912, 1296, 1056, 1008, 672, 2160, 384, 2304, 1440, 192, 288, 4416, 504, 504], [744, 744, 744, 744, 504, 1224, 504, 1224, 984, 984, 504, 1944, 504, 1944, 5904, 144], [744, 744, 744, 744, 504, 1224, 504, 1224, 984, 984, 504, 1944, 504, 1944, 144, 5904]]⟩
theorem row073_inv : checkMatrix row073 row073_w = true := by decide +kernel
def row074_w : Witness := ⟨[0, 1, 0, 1, 0, 2, 1, 4, 2, 3, 2, 3, 3, 4, 4, 4], 384, 95, [[516, 8, 4, 264, 112, 48, 236, 60, 68, 72, 68, 72, 44, 124, 104, 104], [0, 516, 256, 4, 236, 44, 104, 56, 128, 68, 128, 68, 104, 56, 68, 68], [4, 264, 516, 8, 112, 48, 236, 60, 68, 72, 68, 72, 44, 124, 104, 104], [256, 4, 0, 516, 236, 44, 104, 56, 128, 68, 128, 68, 104, 56, 68, 68], [44, 48, 44, 48, 408, 88, 20, 100, 236, 112, 236, 112, 212, 36, 80, 80], [236, 112, 236, 112, 88, 408, 212, 36, 44, 48, 44, 48, 20, 100, 80, 80], [56, 60, 56, 60, 36, 100, 416, 112, 56, 124, 56, 124, 32, 240, 188, 188], [104, 236, 104, 236, 212, 20, 80, 416, 104, 44, 104, 44, 80, 32, 44, 44], [68, 72, 68, 72, 48, 112, 44, 124, 516, 8, 4, 264, 236, 60, 104, 104], [128, 68, 128, 68, 44, 236, 104, 56, 0, 516, 256, 4, 104, 56, 68, 68], [68, 72, 68, 72, 48, 112, 44, 124, 4, 264, 516, 8, 236, 60, 104, 104], [128, 68, 128, 68, 44, 236, 104, 56, 256, 4, 0, 516, 104, 56, 68, 68], [56, 124, 56, 124, 100, 36, 32, 240, 56, 60, 56, 60, 416, 112, 188, 188], [104, 44, 104, 44, 20, 212, 80, 32, 104, 236, 104, 236, 80, 416, 44, 44], [68, 104, 68, 104, 80, 80, 44, 188, 68, 104, 68, 104, 44, 188, 584, 8], [68, 104, 68, 104, 80, 80, 44, 188, 68, 104, 68, 104, 44, 188, 8, 584]]⟩
theorem row074_inv : checkMatrix row074 row074_w = true := by decide +kernel
def row075_w : Witness := ⟨[0, 0, 0, 1, 0, 1, 1, 1, 1, 1], 840, 210, [[1260, 0, 378, 126, 378, 126, 168, 168, 168, 168], [0, 1260, 378, 126, 378, 126, 168, 168, 168, 168], [126, 126, 954, 162, 54, 342, 294, 294, 294, 294], [378, 378, 186, 954, 486, 54, 126, 126, 126, 126], [126, 126, 54, 342, 954, 162, 294, 294, 294, 294], [378, 378, 486, 54, 186, 954, 126, 126, 126, 126], [168, 168, 126, 294, 126, 294, 1141, 91, 266, 266], [168, 168, 126, 294, 126, 294, 91, 1141, 266, 266], [168, 168, 126, 294, 126, 294, 266, 266, 1141, 91], [168, 168, 126, 294, 126, 294, 266, 266, 91, 1141]]⟩
theorem row075_inv : checkMatrix row075 row075_w = true := by decide +kernel
def row076_w : Witness := ⟨[0, 1, 0, 2, 0, 2, 1, 1, 1, 2, 2, 2], 8064, 1981, [[8904, 2016, 1092, 1512, 1092, 1512, 3738, 3738, 4788, 588, 1428, 1428], [1008, 8904, 4620, 1680, 4620, 1680, 882, 882, 252, 2772, 2268, 2268], [1680, 1512, 9900, 1200, 684, 3504, 1554, 1554, 924, 3444, 2940, 2940], [4620, 1092, 216, 9900, 4824, 684, 1974, 1974, 2184, 1344, 1512, 1512], [1680, 1512, 684, 3504, 9900, 1200, 1554, 1554, 924, 3444, 2940, 2940], [4620, 1092, 4824, 684, 216, 9900, 1974, 1974, 2184, 1344, 1512, 1512], [882, 3738, 1974, 1554, 1974, 1554, 12096, 0, 3654, 1134, 1638, 1638], [882, 3738, 1974, 1554, 1974, 1554, 0, 12096, 3654, 1134, 1638, 1638], [2772, 588, 1344, 3444, 1344, 3444, 1134, 1134, 9072, 1512, 3024, 3024], [252, 4788, 2184, 924, 2184, 924, 3654, 3654, 1848, 9072, 1176, 1176], [2268, 1428, 1512, 2940, 1512, 2940, 1638, 1638, 1176, 3024, 11256, 504], [2268, 1428, 1512, 2940, 1512, 2940, 1638, 1638, 1176, 3024, 504, 11256]]⟩
theorem row076_inv : checkMatrix row076 row076_w = true := by decide +kernel
def row077_w : Witness := ⟨[0, 1, 0, 1, 0, 4, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4], 192, 43, [[264, 0, 8, 128, 52, 40, 124, 16, 28, 28, 28, 28, 16, 52, 16, 52], [0, 264, 128, 8, 124, 16, 52, 40, 28, 28, 28, 28, 16, 52, 16, 52], [8, 128, 264, 0, 52, 40, 124, 16, 28, 28, 28, 28, 16, 52, 16, 52], [128, 8, 0, 264, 124, 16, 52, 40, 28, 28, 28, 28, 16, 52, 16, 52], [16, 40, 16, 40, 220, 16, 4, 88, 52, 52, 52, 52, 40, 76, 40, 76], [124, 52, 124, 52, 40, 220, 112, 4, 16, 16, 16, 16, 4, 40, 4, 40], [40, 16, 40, 16, 4, 88, 220, 16, 52, 52, 52, 52, 40, 76, 40, 76], [52, 124, 52, 124, 112, 4, 40, 220, 16, 16, 16, 16, 4, 40, 4, 40], [28, 28, 28, 28, 16, 52, 16, 52, 264, 0, 8, 128, 52, 40, 124, 16], [28, 28, 28, 28, 16, 52, 16, 52, 0, 264, 128, 8, 124, 16, 52, 40], [28, 28, 28, 28, 16, 52, 16, 52, 8, 128, 264, 0, 52, 40, 124, 16], [28, 28, 28, 28, 16, 52, 16, 52, 128, 8, 0, 264, 124, 16, 52, 40], [52, 52, 52, 52, 40, 76, 40, 76, 16, 40, 16, 40, 220, 16, 4, 88], [16, 16, 16, 16, 4, 40, 4, 40, 124, 52, 124, 52, 40, 220, 112, 4], [52, 52, 52, 52, 40, 76, 40, 76, 40, 16, 40, 16, 4, 88, 220, 16], [16, 16, 16, 16, 4, 40, 4, 40, 52, 124, 52, 124, 112, 4, 40, 220]]⟩
theorem row077_inv : checkMatrix row077 row077_w = true := by decide +kernel
def row078_w : Witness := ⟨[0, 2, 0, 2, 0, 2, 1, 1, 1, 2, 1, 2], 5544, 1232, [[6996, 330, 660, 1914, 660, 1914, 1155, 1155, 924, 1848, 924, 1848], [198, 6996, 3366, 660, 3366, 660, 693, 693, 462, 1386, 462, 1386], [660, 1914, 6996, 330, 660, 1914, 1155, 1155, 924, 1848, 924, 1848], [3366, 660, 198, 6996, 3366, 660, 693, 693, 462, 1386, 462, 1386], [660, 1914, 660, 1914, 6996, 330, 1155, 1155, 924, 1848, 924, 1848], [3366, 660, 3366, 660, 198, 6996, 693, 693, 462, 1386, 462, 1386], [693, 1155, 693, 1155, 693, 1155, 8316, 0, 2541, 693, 2541, 693], [693, 1155, 693, 1155, 693, 1155, 0, 8316, 2541, 693, 2541, 693], [1386, 1848, 1386, 1848, 1386, 1848, 693, 693, 6258, 630, 210, 2142], [462, 924, 462, 924, 462, 924, 2541, 2541, 1302, 6258, 3318, 210], [1386, 1848, 1386, 1848, 1386, 1848, 693, 693, 210, 2142, 6258, 630], [462, 924, 462, 924, 462, 924, 2541, 2541, 3318, 210, 1302, 6258]]⟩
theorem row078_inv : checkMatrix row078 row078_w = true := by decide +kernel
def row079_w : Witness := ⟨[0, 1, 0, 2, 0, 2, 1, 2, 1, 3, 2, 3, 3, 3], 7420, 1715, [[8730, 340, 560, 1840, 560, 1840, 4430, 550, 4110, 1190, 1320, 2120, 1920, 1920], [740, 8730, 4470, 1270, 4470, 1270, 360, 2640, 1160, 1040, 2570, 570, 1070, 1070], [1270, 1840, 9452, 316, 548, 3284, 890, 3170, 1690, 1570, 3100, 1100, 1600, 1600], [4470, 560, 24, 9452, 4476, 548, 2130, 1330, 2370, 850, 1680, 1080, 1230, 1230], [1270, 1840, 548, 3284, 9452, 316, 890, 3170, 1690, 1570, 3100, 1100, 1600, 1600], [4470, 560, 4476, 548, 24, 9452, 2130, 1330, 2370, 850, 1680, 1080, 1230, 1230], [2640, 550, 1330, 3170, 1330, 3170, 8980, 620, 1100, 1540, 3350, 790, 1430, 1430], [360, 4430, 2130, 890, 2130, 890, 120, 8980, 4140, 940, 930, 2010, 1740, 1740], [1040, 1190, 850, 1570, 850, 1570, 940, 1540, 8180, 1900, 350, 4510, 3470, 3470], [1160, 4110, 2370, 1690, 2370, 1690, 4140, 1100, 600, 8180, 2430, 150, 720, 720], [570, 2120, 1080, 1100, 1080, 1100, 2010, 790, 150, 4510, 8280, 1800, 3420, 3420], [2570, 1320, 1680, 3100, 1680, 3100, 930, 3350, 2430, 350, 900, 8280, 870, 870], [1070, 1920, 1230, 1600, 1230, 1600, 1740, 1430, 720, 3470, 870, 3420, 11130, 0], [1070, 1920, 1230, 1600, 1230, 1600, 1740, 1430, 720, 3470, 870, 3420, 0, 11130]]⟩
theorem row079_inv : checkMatrix row079 row079_w = true := by decide +kernel
def row080_w : Witness := ⟨[0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5], 180, 43, [[246, 0, 6, 120, 50, 32, 116, 14, 28, 58, 44, 26, 62, 20, 30, 36, 30, 36], [0, 246, 120, 6, 116, 14, 50, 32, 58, 28, 62, 20, 44, 26, 36, 30, 36, 30], [6, 120, 246, 0, 50, 32, 116, 14, 28, 58, 44, 26, 62, 20, 30, 36, 30, 36], [120, 6, 0, 246, 116, 14, 50, 32, 58, 28, 62, 20, 44, 26, 36, 30, 36, 30], [14, 32, 14, 32, 202, 16, 4, 70, 108, 18, 100, 34, 46, 52, 62, 44, 62, 44], [116, 50, 116, 50, 40, 202, 106, 4, 18, 48, 34, 16, 52, 10, 20, 26, 20, 26], [32, 14, 32, 14, 4, 70, 202, 16, 18, 108, 46, 52, 100, 34, 44, 62, 44, 62], [50, 116, 50, 116, 106, 4, 40, 202, 48, 18, 52, 10, 34, 16, 26, 20, 26, 20], [28, 58, 28, 58, 48, 18, 18, 108, 218, 8, 18, 48, 108, 18, 28, 58, 28, 58], [58, 28, 58, 28, 18, 108, 48, 18, 8, 218, 108, 18, 18, 48, 58, 28, 58, 28], [20, 26, 20, 26, 16, 34, 10, 52, 18, 48, 202, 40, 4, 106, 116, 50, 116, 50], [62, 44, 62, 44, 34, 100, 52, 46, 108, 18, 16, 202, 70, 4, 14, 32, 14, 32], [26, 20, 26, 20, 10, 52, 16, 34, 48, 18, 4, 106, 202, 40, 50, 116, 50, 116], [44, 62, 44, 62, 52, 46, 34, 100, 18, 108, 70, 4, 16, 202, 32, 14, 32, 14], [30, 36, 30, 36, 26, 44, 20, 62, 28, 58, 32, 50, 14, 116, 246, 0, 6, 120], [36, 30, 36, 30, 20, 62, 26, 44, 58, 28, 14, 116, 32, 50, 0, 246, 120, 6], [30, 36, 30, 36, 26, 44, 20, 62, 28, 58, 32, 50, 14, 116, 6, 120, 246, 0], [36, 30, 36, 30, 20, 62, 26, 44, 58, 28, 14, 116, 32, 50, 120, 6, 0, 246]]⟩
theorem row080_inv : checkMatrix row080 row080_w = true := by decide +kernel
def row081_w : Witness := ⟨[0, 0, 0, 1, 0, 2, 1, 2, 1, 2, 1, 2], 1008, 245, [[1512, 0, 462, 126, 462, 126, 210, 210, 210, 210, 210, 210], [0, 1512, 462, 126, 462, 126, 210, 210, 210, 210, 210, 210], [126, 126, 1128, 144, 48, 360, 444, 228, 444, 228, 444, 228], [462, 462, 240, 1128, 600, 48, 132, 204, 132, 204, 132, 204], [126, 126, 48, 360, 1128, 144, 228, 444, 228, 444, 228, 444], [462, 462, 600, 48, 240, 1128, 204, 132, 204, 132, 204, 132], [210, 210, 204, 228, 132, 444, 1284, 60, 150, 438, 150, 438], [210, 210, 132, 444, 204, 228, 60, 1284, 438, 150, 438, 150], [210, 210, 204, 228, 132, 444, 150, 438, 1284, 60, 150, 438], [210, 210, 132, 444, 204, 228, 438, 150, 60, 1284, 438, 150], [210, 210, 204, 228, 132, 444, 150, 438, 150, 438, 1284, 60], [210, 210, 132, 444, 204, 228, 438, 150, 438, 150, 60, 1284]]⟩
theorem row081_inv : checkMatrix row081 row081_w = true := by decide +kernel
def row082_w : Witness := ⟨[0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 4, 3, 4, 4, 4], 2688, 609, [[3360, 0, 252, 840, 252, 840, 1596, 168, 1596, 168, 756, 420, 756, 420, 504, 504], [0, 3360, 1596, 168, 1596, 168, 252, 840, 252, 840, 756, 420, 756, 420, 504, 504], [168, 840, 3236, 80, 292, 592, 100, 1648, 740, 368, 1500, 396, 348, 780, 672, 672], [1596, 252, 104, 3236, 1576, 292, 1000, 100, 680, 740, 384, 432, 960, 240, 420, 420], [168, 840, 292, 592, 3236, 80, 740, 368, 100, 1648, 348, 780, 1500, 396, 672, 672], [1596, 252, 1576, 292, 104, 3236, 680, 740, 1000, 100, 960, 240, 384, 432, 420, 420], [840, 168, 100, 1648, 740, 368, 3236, 80, 292, 592, 1500, 396, 348, 780, 672, 672], [252, 1596, 1000, 100, 680, 740, 104, 3236, 1576, 292, 384, 432, 960, 240, 420, 420], [840, 168, 740, 368, 100, 1648, 292, 592, 3236, 80, 348, 780, 1500, 396, 672, 672], [252, 1596, 680, 740, 1000, 100, 1576, 292, 104, 3236, 960, 240, 384, 432, 420, 420], [420, 420, 432, 396, 240, 780, 432, 396, 240, 780, 2952, 696, 72, 1656, 1260, 1260], [756, 756, 384, 1500, 960, 348, 384, 1500, 960, 348, 216, 2952, 792, 72, 252, 252], [420, 420, 240, 780, 432, 396, 240, 780, 432, 396, 72, 1656, 2952, 696, 1260, 1260], [756, 756, 960, 348, 384, 1500, 960, 348, 384, 1500, 792, 72, 216, 2952, 252, 252], [504, 504, 420, 672, 420, 672, 420, 672, 420, 672, 252, 1260, 252, 1260, 4032, 0], [504, 504, 420, 672, 420, 672, 420, 672, 420, 672, 252, 1260, 252, 1260, 0, 4032]]⟩
theorem row082_inv : checkMatrix row082 row082_w = true := by decide +kernel
def row083_w : Witness := ⟨[0, 2, 0, 2, 0, 3, 1, 2, 1, 2, 1, 3, 3, 3], 1960, 470, [[2457, 161, 105, 945, 413, 329, 399, 847, 399, 847, 707, 231, 350, 350], [49, 2457, 1225, 105, 1141, 273, 343, 399, 343, 399, 259, 567, 490, 490], [105, 945, 2457, 161, 413, 329, 399, 847, 399, 847, 707, 231, 350, 350], [1225, 105, 49, 2457, 1141, 273, 343, 399, 343, 399, 259, 567, 490, 490], [273, 329, 273, 329, 2149, 497, 567, 231, 567, 231, 91, 1183, 910, 910], [1141, 413, 1141, 413, 273, 2149, 259, 707, 259, 707, 567, 91, 210, 210], [399, 847, 399, 847, 707, 231, 2457, 161, 105, 945, 413, 329, 350, 350], [343, 399, 343, 399, 259, 567, 49, 2457, 1225, 105, 1141, 273, 490, 490], [399, 847, 399, 847, 707, 231, 105, 945, 2457, 161, 413, 329, 350, 350], [343, 399, 343, 399, 259, 567, 1225, 105, 49, 2457, 1141, 273, 490, 490], [567, 231, 567, 231, 91, 1183, 273, 329, 273, 329, 2149, 497, 910, 910], [259, 707, 259, 707, 567, 91, 1141, 413, 1141, 413, 273, 2149, 210, 210], [490, 350, 490, 350, 210, 910, 490, 350, 490, 350, 210, 910, 2940, 0], [490, 350, 490, 350, 210, 910, 490, 350, 490, 350, 210, 910, 0, 2940]]⟩
theorem row083_inv : checkMatrix row083 row083_w = true := by decide +kernel
def row084_w : Witness := ⟨[0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 4, 3, 5, 3, 5, 4, 5], 108, 25, [[144, 0, 0, 72, 30, 12, 66, 12, 18, 18, 18, 18, 36, 18, 36, 18, 12, 30], [0, 144, 72, 0, 66, 12, 30, 12, 36, 18, 36, 18, 18, 18, 18, 18, 30, 12], [0, 72, 144, 0, 30, 12, 66, 12, 18, 18, 18, 18, 36, 18, 36, 18, 12, 30], [72, 0, 0, 144, 66, 12, 30, 12, 36, 18, 36, 18, 18, 18, 18, 18, 30, 12], [12, 12, 12, 12, 114, 24, 6, 24, 66, 30, 66, 30, 12, 30, 12, 30, 60, 6], [66, 30, 66, 30, 24, 114, 60, 6, 12, 12, 12, 12, 30, 12, 30, 12, 6, 24], [12, 12, 12, 12, 6, 24, 114, 24, 12, 30, 12, 30, 66, 30, 66, 30, 6, 60], [30, 66, 30, 66, 60, 6, 24, 114, 30, 12, 30, 12, 12, 12, 12, 12, 24, 6], [18, 18, 18, 18, 12, 30, 12, 30, 144, 0, 0, 72, 18, 36, 18, 36, 66, 12], [36, 18, 36, 18, 12, 66, 30, 12, 0, 144, 72, 0, 18, 18, 18, 18, 30, 12], [18, 18, 18, 18, 12, 30, 12, 30, 0, 72, 144, 0, 18, 36, 18, 36, 66, 12], [36, 18, 36, 18, 12, 66, 30, 12, 72, 0, 0, 144, 18, 18, 18, 18, 30, 12], [18, 18, 18, 18, 12, 30, 12, 30, 18, 36, 18, 36, 144, 0, 0, 72, 12, 66], [18, 36, 18, 36, 30, 12, 12, 66, 18, 18, 18, 18, 0, 144, 72, 0, 12, 30], [18, 18, 18, 18, 12, 30, 12, 30, 18, 36, 18, 36, 0, 72, 144, 0, 12, 66], [18, 36, 18, 36, 30, 12, 12, 66, 18, 18, 18, 18, 72, 0, 0, 144, 12, 30], [12, 30, 12, 30, 24, 6, 6, 60, 12, 12, 12, 12, 30, 66, 30, 66, 114, 24], [30, 12, 30, 12, 6, 60, 24, 6, 30, 66, 30, 66, 12, 12, 12, 12, 24, 114]]⟩
theorem row084_inv : checkMatrix row084 row084_w = true := by decide +kernel
def row085_w : Witness := ⟨[0, 1, 0, 1, 0, 2, 1, 2, 2, 2, 2, 2], 168, 44, [[228, 0, 4, 112, 42, 36, 102, 24, 37, 37, 37, 37], [0, 228, 112, 4, 102, 24, 42, 36, 37, 37, 37, 37], [4, 112, 228, 0, 42, 36, 102, 24, 37, 37, 37, 37], [112, 4, 0, 228, 102, 24, 42, 36, 37, 37, 37, 37], [24, 36, 24, 36, 190, 40, 10, 76, 65, 65, 65, 65], [102, 42, 102, 42, 28, 190, 88, 10, 23, 23, 23, 23], [36, 24, 36, 24, 10, 76, 190, 40, 65, 65, 65, 65], [42, 102, 42, 102, 88, 10, 28, 190, 23, 23, 23, 23], [37, 37, 37, 37, 23, 65, 23, 65, 233, 23, 58, 58], [37, 37, 37, 37, 23, 65, 23, 65, 23, 233, 58, 58], [37, 37, 37, 37, 23, 65, 23, 65, 58, 58, 233, 23], [37, 37, 37, 37, 23, 65, 23, 65, 58, 58, 23, 233]]⟩
theorem row085_inv : checkMatrix row085 row085_w = true := by decide +kernel
def row086_w : Witness := ⟨[0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 3, 3, 3], 1176, 313, [[1603, 21, 35, 805, 329, 217, 735, 175, 231, 301, 231, 301, 287, 287], [0, 1603, 784, 35, 735, 133, 308, 238, 392, 217, 392, 217, 252, 252], [35, 805, 1603, 21, 329, 217, 735, 175, 231, 301, 231, 301, 287, 287], [784, 35, 0, 1603, 735, 133, 308, 238, 392, 217, 392, 217, 252, 252], [133, 217, 133, 217, 1309, 217, 49, 469, 721, 301, 721, 301, 385, 385], [735, 329, 735, 329, 245, 1309, 651, 91, 147, 217, 147, 217, 203, 203], [238, 175, 238, 175, 91, 469, 1330, 280, 238, 553, 238, 553, 490, 490], [308, 735, 308, 735, 651, 49, 224, 1330, 308, 133, 308, 133, 168, 168], [217, 301, 217, 301, 217, 301, 133, 553, 1477, 217, 133, 553, 469, 469], [392, 231, 392, 231, 147, 721, 308, 238, 56, 1477, 728, 133, 252, 252], [217, 301, 217, 301, 217, 301, 133, 553, 133, 553, 1477, 217, 469, 469], [392, 231, 392, 231, 147, 721, 308, 238, 728, 133, 56, 1477, 252, 252], [252, 287, 252, 287, 203, 385, 168, 490, 252, 469, 252, 469, 1680, 112], [252, 287, 252, 287, 203, 385, 168, 490, 252, 469, 252, 469, 112, 1680]]⟩
theorem row086_inv : checkMatrix row086 row086_w = true := by decide +kernel
def row087_w : Witness := ⟨[0, 1, 0, 1, 0, 3, 1, 3, 2, 3, 2, 3, 2, 3], 6468, 1583, [[8820, 0, 196, 4312, 1694, 1316, 4046, 728, 1022, 1484, 1022, 1484, 1022, 1484], [0, 8820, 4312, 196, 4046, 728, 1694, 1316, 1022, 1484, 1022, 1484, 1022, 1484], [196, 4312, 8820, 0, 1694, 1316, 4046, 728, 1022, 1484, 1022, 1484, 1022, 1484], [4312, 196, 0, 8820, 4046, 728, 1694, 1316, 1022, 1484, 1022, 1484, 1022, 1484], [728, 1316, 728, 1316, 7322, 1064, 266, 2828, 1946, 2408, 1946, 2408, 1946, 2408], [4046, 1694, 4046, 1694, 1232, 7322, 3584, 266, 560, 1022, 560, 1022, 560, 1022], [1316, 728, 1316, 728, 266, 2828, 7322, 1064, 1946, 2408, 1946, 2408, 1946, 2408], [1694, 4046, 1694, 4046, 3584, 266, 1232, 7322, 560, 1022, 560, 1022, 560, 1022], [1484, 1484, 1484, 1484, 1022, 2408, 1022, 2408, 8414, 560, 1022, 2408, 1022, 2408], [1022, 1022, 1022, 1022, 560, 1946, 560, 1946, 560, 8414, 4256, 1022, 4256, 1022], [1484, 1484, 1484, 1484, 1022, 2408, 1022, 2408, 1022, 2408, 8414, 560, 1022, 2408], [1022, 1022, 1022, 1022, 560, 1946, 560, 1946, 4256, 1022, 560, 8414, 4256, 1022], [1484, 1484, 1484, 1484, 1022, 2408, 1022, 2408, 1022, 2408, 1022, 2408, 8414, 560], [1022, 1022, 1022, 1022, 560, 1946, 560, 1946, 4256, 1022, 4256, 1022, 560, 8414]]⟩
theorem row087_inv : checkMatrix row087 row087_w = true := by decide +kernel
def row088_w : Witness := ⟨[0, 0, 0, 1, 0, 1, 0, 1, 1, 1], 900, 177, [[1200, 0, 270, 120, 270, 120, 270, 120, 150, 150], [0, 1200, 270, 120, 270, 120, 270, 120, 150, 150], [120, 120, 1030, 80, 70, 320, 70, 320, 270, 270], [270, 270, 80, 1030, 320, 70, 320, 70, 120, 120], [120, 120, 70, 320, 1030, 80, 70, 320, 270, 270], [270, 270, 320, 70, 80, 1030, 320, 70, 120, 120], [120, 120, 70, 320, 70, 320, 1030, 80, 270, 270], [270, 270, 320, 70, 320, 70, 80, 1030, 120, 120], [150, 150, 120, 270, 120, 270, 120, 270, 1200, 0], [150, 150, 120, 270, 120, 270, 120, 270, 0, 1200]]⟩
theorem row088_inv : checkMatrix row088 row088_w = true := by decide +kernel
end Kemeny.Bounds
end InvPart4Source
noncomputable section SmallPart4Source
namespace Kemeny.Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem row067_small : (shortMax row067 && shortMin row067) = true := by decide +kernel
theorem row068_small : (shortMax row068 && shortMin row068) = true := by decide +kernel
theorem row069_small : (shortMax row069 && shortMin row069) = true := by decide +kernel
theorem row070_small : (shortMax row070 && shortMin row070) = true := by decide +kernel
theorem row071_small : (shortMax row071 && shortMin row071) = true := by decide +kernel
theorem row072_small : (shortMax row072 && shortMin row072) = true := by decide +kernel
theorem row073_small : (shortMax row073 && shortMin row073) = true := by decide +kernel
theorem row074_small : (shortMax row074 && shortMin row074) = true := by decide +kernel
theorem row075_small : (shortMax row075 && shortMin row075) = true := by decide +kernel
theorem row076_small : (shortMax row076 && shortMin row076) = true := by decide +kernel
theorem row077_small : (shortMax row077 && shortMin row077) = true := by decide +kernel
theorem row078_small : (shortMax row078 && shortMin row078) = true := by decide +kernel
theorem row079_small : (shortMax row079 && shortMin row079) = true := by decide +kernel
theorem row080_small : (shortMax row080 && shortMin row080) = true := by decide +kernel
theorem row081_small : (shortMax row081 && shortMin row081) = true := by decide +kernel
theorem row082_small : (shortMax row082 && shortMin row082) = true := by decide +kernel
theorem row083_small : (shortMax row083 && shortMin row083) = true := by decide +kernel
theorem row084_small : (shortMax row084 && shortMin row084) = true := by decide +kernel
theorem row085_small : (shortMax row085 && shortMin row085) = true := by decide +kernel
theorem row086_small : (shortMax row086 && shortMin row086) = true := by decide +kernel
theorem row087_small : (shortMax row087 && shortMin row087) = true := by decide +kernel
theorem row088_small : (shortMax row088 && shortMin row088) = true := by decide +kernel
end Kemeny.Bounds
end SmallPart4Source
noncomputable section BoundPart5Source
namespace Kemeny.Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def row089 : Row := ⟨10101021423243434, [1, 2, 1, 1, 1, 1, 1, 2], [[2955, 3220, 2995, 2995, 3370, 3385, 3559, 3559], [3220, 2955, 2995, 2995, 3370, 3385, 3559, 3559], [2995, 2995, 2280, 2730, 2820, 2850, 3084, 3084], [2995, 2995, 2730, 2280, 2940, 2940, 3054, 3054], [3370, 3370, 2820, 2940, 2550, 2940, 3024, 3024], [3385, 3385, 2850, 2940, 2940, 2640, 3144, 3144], [3559, 3559, 3084, 3054, 3024, 3144, 2784, 3102], [3559, 3559, 3084, 3054, 3024, 3144, 3102, 2784]], 795, [1232, 1232, 0, 0, 0, 0, 943, 943], 14319874, 5333400⟩
theorem row089_ok : check row089 = true := by decide +kernel
def row090 : Row := ⟨101010213232323, [1, 2, 1, 1, 1, 2, 2], [[156, 170, 158, 158, 185, 185, 185], [170, 156, 158, 158, 185, 185, 185], [158, 158, 120, 144, 159, 159, 159], [158, 158, 144, 120, 159, 159, 159], [185, 185, 159, 159, 144, 165, 165], [185, 185, 159, 159, 165, 144, 165], [185, 185, 159, 159, 165, 165, 144]], 42, [81, 81, 0, 0, 44, 44, 44], 50826, 16968⟩
theorem row090_ok : check row090 = true := by decide +kernel
def row091 : Row := ⟨1010102132425343545, [1, 2, 1, 1, 1, 1, 1, 1, 1], [[624, 680, 632, 632, 720, 720, 720, 720, 746], [680, 624, 632, 632, 720, 720, 720, 720, 746], [632, 632, 480, 576, 604, 604, 628, 628, 642], [632, 632, 576, 480, 628, 628, 604, 604, 642], [720, 720, 604, 628, 561, 631, 637, 651, 646], [720, 720, 604, 628, 631, 561, 651, 637, 646], [720, 720, 628, 604, 637, 651, 561, 631, 646], [720, 720, 628, 604, 651, 637, 631, 561, 646], [746, 746, 642, 642, 646, 646, 646, 646, 588]], 168, [25, 25, 0, 0, 2, 2, 2, 2, 26], 57756, 18144⟩
theorem row091_ok : check row091 = true := by decide +kernel
def row092 : Row := ⟨10101021324243434, [1, 2, 1, 1, 1, 2, 1, 2], [[111, 121, 112, 112, 130, 130, 130, 130], [121, 111, 112, 112, 130, 130, 130, 130], [112, 112, 84, 102, 108, 108, 114, 114], [112, 112, 102, 84, 114, 114, 108, 108], [130, 130, 108, 114, 102, 114, 120, 120], [130, 130, 108, 114, 114, 102, 120, 120], [130, 130, 114, 108, 120, 120, 102, 114], [130, 130, 114, 108, 120, 120, 114, 102]], 30, [16, 16, 0, 0, 7, 7, 7, 7], 7352, 2640⟩
theorem row092_ok : check row092 = true := by decide +kernel
def row093 : Row := ⟨1010102121222, [1, 2, 1, 1, 2, 3], [[10857, 12111, 11682, 12297, 12297, 13882], [12111, 10857, 11682, 12297, 12297, 13882], [11682, 11682, 9570, 11670, 11670, 12760], [12297, 12297, 11670, 9945, 11655, 12880], [12297, 12297, 11670, 11655, 9945, 12880], [13882, 13882, 12760, 12880, 12880, 11495]], 3135, [217, 217, 0, 0, 0, 436], 11036608, 1310700⟩
theorem row093_ok : check row093 = true := by decide +kernel
def row094 : Row := ⟨101020312132333, [1, 1, 1, 1, 1, 1, 3], [[264, 297, 291, 297, 291, 300, 338], [297, 264, 291, 297, 300, 291, 338], [291, 291, 246, 300, 291, 291, 320], [297, 297, 300, 264, 291, 291, 338], [291, 300, 291, 291, 246, 291, 320], [300, 291, 291, 291, 291, 246, 320], [338, 338, 320, 338, 320, 320, 286]], 78, [1, 1, 0, 1, 0, 0, 3], 1872, 180⟩
theorem row094_ok : check row094 = true := by decide +kernel
def row095 : Row := ⟨102020312131323, [1, 2, 1, 1, 1, 2, 1], [[226, 252, 244, 254, 274, 274, 256], [252, 226, 244, 254, 274, 274, 256], [244, 244, 202, 242, 254, 254, 242], [254, 254, 242, 202, 244, 244, 242], [274, 274, 254, 244, 226, 252, 256], [274, 274, 254, 244, 252, 226, 256], [256, 256, 242, 242, 256, 256, 210]], 65, [1, 1, 0, 0, 1, 1, 0], 1026, 124⟩
theorem row095_ok : check row095 = true := by decide +kernel
def row096 : Row := ⟨101020213132323, [1, 1, 2, 1, 2, 1, 2], [[60, 74, 74, 74, 74, 75, 75], [74, 69, 77, 83, 83, 79, 79], [74, 77, 69, 83, 83, 79, 79], [74, 83, 83, 69, 77, 79, 79], [74, 83, 83, 77, 69, 79, 79], [75, 79, 79, 79, 79, 65, 75], [75, 79, 79, 79, 79, 75, 65]], 20, [0, 9, 9, 9, 9, 2, 2], 3124, 320⟩
theorem row096_ok : check row096 = true := by decide +kernel
def row097 : Row := ⟨100000000, [3, 3, 3, 3], [[40, 49, 49, 49], [49, 40, 49, 49], [49, 49, 40, 49], [49, 49, 49, 40]], 12, [1, 1, 1, 1], 187, 0⟩
theorem row097_ok : check row097 = true := by decide +kernel
def row098 : Row := ⟨10102031214243434, [1, 1, 1, 1, 1, 1, 1, 2], [[3530, 3970, 3870, 3995, 3925, 4035, 4269, 4269], [3970, 3530, 3870, 3995, 4035, 3925, 4269, 4269], [3870, 3870, 3230, 4020, 3910, 3910, 3914, 3914], [3995, 3995, 4020, 3575, 3940, 3940, 4324, 4324], [3925, 4035, 3910, 3940, 3365, 3915, 4119, 4119], [4035, 3925, 3910, 3940, 3915, 3365, 4119, 4119], [4269, 4269, 3914, 4324, 4119, 4119, 3629, 4047], [4269, 4269, 3914, 4324, 4119, 4119, 4047, 3629]], 1045, [1715, 1715, 0, 2824, 0, 0, 3143, 3143], 50979314, 4735940⟩
theorem row098_ok : check row098 = true := by decide +kernel
def row099 : Row := ⟨10101011111, [1, 2, 2, 3, 3], [[1260, 1435, 1435, 1572, 1572], [1435, 1260, 1435, 1572, 1572], [1435, 1435, 1260, 1572, 1572], [1572, 1572, 1572, 1309, 1584], [1572, 1572, 1572, 1584, 1309]], 385, [251, 251, 251, 586, 586], 2879014, 0⟩
theorem row099_ok : check row099 = true := by decide +kernel
def row100 : Row := ⟨1010202121222, [1, 1, 2, 1, 2, 3], [[288, 334, 334, 334, 334, 369], [334, 297, 337, 353, 353, 370], [334, 337, 297, 353, 353, 370], [334, 353, 353, 297, 337, 370], [334, 353, 353, 337, 297, 370], [369, 370, 370, 370, 370, 315]], 90, [0, 11, 11, 11, 11, 28], 25100, 144⟩
theorem row100_ok : check row100 = true := by decide +kernel
def row101 : Row := ⟨10101010111, [1, 2, 2, 2, 3], [[92, 108, 108, 108, 115], [108, 92, 108, 108, 115], [108, 108, 92, 108, 115], [108, 108, 108, 92, 115], [115, 115, 115, 115, 98]], 28, [17, 17, 17, 17, 44], 12132, 0⟩
theorem row101_ok : check row101 = true := by decide +kernel
def row102 : Row := ⟨1020202121212, [1, 2, 2, 1, 2, 2], [[90, 102, 102, 110, 110, 110], [102, 90, 102, 110, 110, 110], [102, 102, 90, 110, 110, 110], [110, 110, 110, 90, 102, 102], [110, 110, 110, 102, 90, 102], [110, 110, 110, 102, 102, 90]], 27, [1, 1, 1, 1, 1, 1], 624, 0⟩
theorem row102_ok : check row102 = true := by decide +kernel
def row103 : Row := ⟨1010203121425343545, [1, 1, 1, 1, 1, 1, 1, 1, 1], [[153, 172, 169, 172, 169, 174, 180, 181, 181], [172, 153, 169, 172, 174, 169, 181, 180, 181], [169, 169, 144, 174, 169, 169, 169, 169, 174], [172, 172, 174, 153, 169, 169, 181, 181, 180], [169, 174, 169, 169, 144, 169, 169, 174, 169], [174, 169, 169, 169, 169, 144, 174, 169, 169], [180, 181, 169, 181, 169, 174, 153, 172, 172], [181, 180, 169, 181, 174, 169, 172, 153, 172], [181, 181, 174, 180, 169, 169, 172, 172, 153]], 45, [1, 1, 0, 1, 0, 0, 1, 1, 1], 1039, 90⟩
theorem row103_ok : check row103 = true := by decide +kernel
def row104 : Row := ⟨101020313132323, [1, 1, 1, 1, 2, 1, 2], [[1148, 1316, 1330, 1339, 1339, 1402, 1402], [1316, 1148, 1330, 1402, 1402, 1339, 1339], [1330, 1330, 1190, 1409, 1409, 1409, 1409], [1339, 1402, 1409, 1205, 1358, 1439, 1439], [1339, 1402, 1409, 1358, 1205, 1439, 1439], [1402, 1339, 1409, 1439, 1439, 1205, 1358], [1402, 1339, 1409, 1439, 1439, 1358, 1205]], 357, [0, 0, 65, 73, 73, 73, 73], 488778, 8568⟩
theorem row104_ok : check row104 = true := by decide +kernel
def row105 : Row := ⟨1010202121212, [1, 1, 2, 1, 2, 2], [[1232, 1441, 1441, 1484, 1484, 1484], [1441, 1298, 1463, 1539, 1539, 1539], [1441, 1463, 1298, 1539, 1539, 1539], [1484, 1539, 1539, 1288, 1498, 1498], [1484, 1539, 1539, 1498, 1288, 1498], [1484, 1539, 1539, 1498, 1498, 1288]], 385, [0, 333, 333, 317, 317, 317], 2383002, 24024⟩
theorem row105_ok : check row105 = true := by decide +kernel
def row106 : Row := ⟨10101010101, [1, 2, 2, 2, 2], [[50, 59, 59, 59, 59], [59, 50, 59, 59, 59], [59, 59, 50, 59, 59], [59, 59, 59, 50, 59], [59, 59, 59, 59, 50]], 15, [1, 1, 1, 1, 1], 286, 0⟩
theorem row106_ok : check row106 = true := by decide +kernel
def row107 : Row := ⟨1010102021212, [1, 2, 1, 2, 1, 2], [[40, 46, 47, 47, 47, 47], [46, 40, 47, 47, 47, 47], [47, 47, 40, 46, 47, 47], [47, 47, 46, 40, 47, 47], [47, 47, 47, 47, 40, 46], [47, 47, 47, 47, 46, 40]], 12, [1, 1, 1, 1, 1, 1], 274, 0⟩
theorem row107_ok : check row107 = true := by decide +kernel
def row108 : Row := ⟨101020312132323, [1, 1, 1, 1, 1, 1, 2], [[800, 904, 904, 904, 904, 955, 955], [904, 794, 902, 922, 934, 939, 939], [904, 902, 794, 934, 922, 939, 939], [904, 922, 934, 794, 902, 939, 939], [904, 934, 922, 902, 794, 939, 939], [955, 939, 939, 939, 939, 810, 930], [955, 939, 939, 939, 939, 930, 810]], 240, [64, 53, 53, 53, 53, 102, 102], 437668, 0⟩
theorem row108_ok : check row108 = true := by decide +kernel
def row109 : Row := ⟨10102041314232434, [1, 1, 1, 1, 1, 1, 1, 1], [[555, 631, 634, 631, 634, 651, 658, 658], [631, 555, 634, 651, 658, 631, 634, 658], [634, 634, 564, 658, 654, 658, 654, 660], [631, 651, 658, 555, 634, 631, 658, 634], [634, 658, 654, 634, 564, 658, 660, 654], [651, 631, 658, 631, 658, 555, 634, 634], [658, 634, 654, 658, 660, 634, 564, 654], [658, 658, 660, 634, 654, 634, 654, 564]], 168, [13, 13, 29, 13, 29, 13, 29, 29], 107020, 0⟩
theorem row109_ok : check row109 = true := by decide +kernel
def row110 : Row := ⟨1010203141524253435, [1, 1, 1, 1, 1, 1, 1, 1, 1], [[30, 34, 34, 34, 34, 35, 35, 35, 35], [34, 30, 34, 35, 35, 34, 34, 35, 35], [34, 34, 30, 35, 35, 35, 35, 34, 34], [34, 35, 35, 30, 34, 34, 35, 34, 35], [34, 35, 35, 34, 30, 35, 34, 35, 34], [35, 34, 35, 34, 35, 30, 34, 34, 35], [35, 34, 35, 35, 34, 34, 30, 35, 34], [35, 35, 34, 34, 35, 34, 35, 30, 34], [35, 35, 34, 35, 34, 35, 34, 34, 30]], 9, [1, 1, 1, 1, 1, 1, 1, 1, 1], 306, 0⟩
theorem row110_ok : check row110 = true := by decide +kernel
end Kemeny.Bounds
end BoundPart5Source
noncomputable section InvPart5Source
namespace Kemeny.Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def row089_w : Witness := ⟨[0, 1, 0, 1, 0, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4], 50880, 12925, [[69420, 600, 1580, 34520, 14380, 8920, 32320, 5980, 10840, 10540, 9280, 13660, 9100, 13720, 9100, 13720], [0, 69420, 33920, 1580, 32320, 4780, 13780, 9520, 17260, 7360, 16660, 8560, 10720, 10540, 10720, 10540], [1580, 34520, 69420, 600, 14380, 8920, 32320, 5980, 10840, 10540, 9280, 13660, 9100, 13720, 9100, 13720], [33920, 1580, 0, 69420, 32320, 4780, 13780, 9520, 17260, 7360, 16660, 8560, 10720, 10540, 10720, 10540], [4780, 8920, 4780, 8920, 56620, 7000, 1600, 19420, 30040, 10540, 30400, 9820, 18700, 13720, 18700, 13720], [32320, 14380, 32320, 14380, 11200, 56620, 29140, 2800, 7660, 7360, 6100, 10480, 5920, 10540, 5920, 10540], [9520, 5980, 9520, 5980, 2800, 19420, 57220, 8800, 10780, 20080, 8260, 25120, 13840, 23260, 13840, 23260], [13780, 32320, 13780, 32320, 29140, 1600, 10600, 57220, 14080, 4180, 13480, 5380, 7540, 7360, 7540, 7360], [7360, 10540, 7360, 10540, 7360, 10540, 4180, 20080, 61420, 7360, 4180, 20080, 32800, 10540, 32800, 10540], [17260, 10840, 17260, 10840, 7660, 30040, 14080, 10780, 3160, 61420, 31360, 5020, 5260, 13720, 5260, 13720], [8560, 13660, 8560, 13660, 10480, 9820, 5380, 25120, 5020, 20080, 62980, 5920, 10960, 23260, 10960, 23260], [16660, 9280, 16660, 9280, 6100, 30400, 13480, 8260, 31360, 4180, 1960, 62980, 16180, 7360, 16180, 7360], [10540, 13720, 10540, 13720, 10540, 13720, 7360, 23260, 13720, 10540, 7360, 23260, 66508, 3544, 5452, 23896], [10720, 9100, 10720, 9100, 5920, 18700, 7540, 13840, 5260, 32800, 16180, 10960, 2176, 66508, 32704, 5452], [10540, 13720, 10540, 13720, 10540, 13720, 7360, 23260, 13720, 10540, 7360, 23260, 5452, 23896, 66508, 3544], [10720, 9100, 10720, 9100, 5920, 18700, 7540, 13840, 5260, 32800, 16180, 10960, 32704, 5452, 2176, 66508]]⟩
theorem row089_inv : checkMatrix row089 row089_w = true := by decide +kernel
def row090_w : Witness := ⟨[0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 3, 2, 3], 1176, 302, [[1596, 0, 28, 784, 308, 224, 728, 140, 224, 308, 224, 308, 224, 308], [0, 1596, 784, 28, 728, 140, 308, 224, 308, 224, 308, 224, 308, 224], [28, 784, 1596, 0, 308, 224, 728, 140, 224, 308, 224, 308, 224, 308], [784, 28, 0, 1596, 728, 140, 308, 224, 308, 224, 308, 224, 308, 224], [140, 224, 140, 224, 1316, 224, 56, 476, 560, 308, 560, 308, 560, 308], [728, 308, 728, 308, 224, 1316, 644, 56, 140, 224, 140, 224, 140, 224], [224, 140, 224, 140, 56, 476, 1316, 224, 308, 560, 308, 560, 308, 560], [308, 728, 308, 728, 644, 56, 224, 1316, 224, 140, 224, 140, 224, 140], [224, 308, 224, 308, 224, 308, 140, 560, 1526, 98, 203, 539, 203, 539], [308, 224, 308, 224, 140, 560, 224, 308, 98, 1526, 539, 203, 539, 203], [224, 308, 224, 308, 224, 308, 140, 560, 203, 539, 1526, 98, 203, 539], [308, 224, 308, 224, 140, 560, 224, 308, 539, 203, 98, 1526, 539, 203], [224, 308, 224, 308, 224, 308, 140, 560, 203, 539, 203, 539, 1526, 98], [308, 224, 308, 224, 140, 560, 224, 308, 539, 203, 539, 203, 98, 1526]]⟩
theorem row090_inv : checkMatrix row090 row090_w = true := by decide +kernel
def row091_w : Witness := ⟨[0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5], 1512, 368, [[2052, 0, 36, 1008, 420, 240, 960, 132, 288, 324, 288, 324, 504, 216, 504, 216, 312, 312], [0, 2052, 1008, 36, 960, 132, 420, 240, 504, 216, 504, 216, 288, 324, 288, 324, 312, 312], [36, 1008, 2052, 0, 420, 240, 960, 132, 288, 324, 288, 324, 504, 216, 504, 216, 312, 312], [1008, 36, 0, 2052, 960, 132, 420, 240, 504, 216, 504, 216, 288, 324, 288, 324, 312, 312], [132, 240, 132, 240, 1668, 192, 48, 516, 888, 276, 888, 276, 240, 600, 240, 600, 480, 480], [960, 420, 960, 420, 336, 1668, 876, 48, 204, 240, 204, 240, 420, 132, 420, 132, 228, 228], [240, 132, 240, 132, 48, 516, 1668, 192, 240, 600, 240, 600, 888, 276, 888, 276, 480, 480], [420, 960, 420, 960, 876, 48, 336, 1668, 420, 132, 420, 132, 204, 240, 204, 240, 228, 228], [216, 324, 216, 324, 240, 276, 132, 600, 1854, 108, 90, 612, 198, 936, 450, 432, 942, 186], [504, 288, 504, 288, 204, 888, 420, 240, 63, 1854, 945, 90, 351, 198, 225, 450, 123, 501], [216, 324, 216, 324, 240, 276, 132, 600, 90, 612, 1854, 108, 450, 432, 198, 936, 186, 942], [504, 288, 504, 288, 204, 888, 420, 240, 945, 90, 63, 1854, 225, 450, 351, 198, 501, 123], [324, 216, 324, 216, 132, 600, 240, 276, 198, 936, 450, 432, 1854, 108, 90, 612, 942, 186], [288, 504, 288, 504, 420, 240, 204, 888, 351, 198, 225, 450, 63, 1854, 945, 90, 123, 501], [324, 216, 324, 216, 132, 600, 240, 276, 450, 432, 198, 936, 90, 612, 1854, 108, 186, 942], [288, 504, 288, 504, 420, 240, 204, 888, 225, 450, 351, 198, 945, 90, 63, 1854, 501, 123], [312, 312, 312, 312, 228, 480, 228, 480, 501, 186, 123, 942, 501, 186, 123, 942, 1929, 39], [312, 312, 312, 312, 228, 480, 228, 480, 123, 942, 501, 186, 123, 942, 501, 186, 39, 1929]]⟩
theorem row091_inv : checkMatrix row091 row091_w = true := by decide +kernel
def row092_w : Witness := ⟨[0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 4], 1920, 481, [[2592, 0, 32, 1280, 520, 304, 1192, 208, 352, 424, 352, 424, 640, 328, 640, 328], [0, 2592, 1280, 32, 1192, 208, 520, 304, 640, 328, 640, 328, 352, 424, 352, 424], [32, 1280, 2592, 0, 520, 304, 1192, 208, 352, 424, 352, 424, 640, 328, 640, 328], [1280, 32, 0, 2592, 1192, 208, 520, 304, 640, 328, 640, 328, 352, 424, 352, 424], [208, 304, 208, 304, 2104, 352, 88, 640, 1168, 472, 1168, 472, 304, 760, 304, 760], [1192, 520, 1192, 520, 400, 2104, 1072, 88, 232, 304, 232, 304, 520, 208, 520, 208], [304, 208, 304, 208, 88, 640, 2104, 352, 304, 760, 304, 760, 1168, 472, 1168, 472], [520, 1192, 520, 1192, 1072, 88, 400, 2104, 520, 208, 520, 208, 232, 304, 232, 304], [328, 424, 328, 424, 304, 472, 208, 760, 2440, 208, 136, 976, 424, 880, 424, 880], [640, 352, 640, 352, 232, 1168, 520, 304, 64, 2440, 1216, 136, 352, 424, 352, 424], [328, 424, 328, 424, 304, 472, 208, 760, 136, 976, 2440, 208, 424, 880, 424, 880], [640, 352, 640, 352, 232, 1168, 520, 304, 1216, 136, 64, 2440, 352, 424, 352, 424], [424, 328, 424, 328, 208, 760, 304, 472, 424, 880, 424, 880, 2440, 208, 136, 976], [352, 640, 352, 640, 520, 304, 232, 1168, 352, 424, 352, 424, 64, 2440, 1216, 136], [424, 328, 424, 328, 208, 760, 304, 472, 424, 880, 424, 880, 136, 976, 2440, 208], [352, 640, 352, 640, 520, 304, 232, 1168, 352, 424, 352, 424, 1216, 136, 64, 2440]]⟩
theorem row092_inv : checkMatrix row092 row092_w = true := by decide +kernel
def row093_w : Witness := ⟨[0, 1, 0, 1, 0, 2, 1, 2, 1, 2, 2, 2], 150480, 34969, [[188892, 7128, 8316, 67320, 24684, 34584, 61644, 25344, 61644, 25344, 32604, 32604], [0, 188892, 90288, 8316, 86064, 16764, 27984, 31284, 27984, 31284, 30624, 30624], [8316, 67320, 188892, 7128, 24684, 34584, 61644, 25344, 61644, 25344, 32604, 32604], [90288, 8316, 0, 188892, 86064, 16764, 27984, 31284, 27984, 31284, 30624, 30624], [16764, 34584, 16764, 34584, 172524, 24024, 19404, 62304, 19404, 62304, 53724, 53724], [86064, 24684, 86064, 24684, 12144, 172524, 49104, 12804, 49104, 12804, 20064, 20064], [31284, 25344, 31284, 25344, 12804, 62304, 179364, 20664, 15204, 61704, 52404, 52404], [27984, 61644, 27984, 61644, 49104, 19404, 11184, 179364, 65904, 15204, 25344, 25344], [31284, 25344, 31284, 25344, 12804, 62304, 15204, 61704, 179364, 20664, 52404, 52404], [27984, 61644, 27984, 61644, 49104, 19404, 65904, 15204, 11184, 179364, 25344, 25344], [30624, 32604, 30624, 32604, 20064, 53724, 25344, 52404, 25344, 52404, 207504, 6864], [30624, 32604, 30624, 32604, 20064, 53724, 25344, 52404, 25344, 52404, 6864, 207504]]⟩
theorem row093_inv : checkMatrix row093 row093_w = true := by decide +kernel
def row094_w : Witness := ⟨[0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 3, 3, 3], 7644, 1587, [[9114, 0, 294, 2352, 630, 1680, 4410, 294, 4158, 798, 1806, 1386, 1470, 1470], [0, 9114, 4410, 294, 4158, 798, 294, 2352, 630, 1680, 1806, 1386, 1470, 1470], [294, 2352, 9114, 0, 630, 1680, 294, 4410, 1806, 1386, 4158, 798, 1470, 1470], [4410, 294, 0, 9114, 4158, 798, 2352, 294, 1806, 1386, 630, 1680, 1470, 1470], [798, 1680, 798, 1680, 8778, 1008, 1386, 1386, 546, 3066, 546, 3066, 2562, 2562], [4158, 630, 4158, 630, 84, 8778, 1806, 1806, 2436, 546, 2436, 546, 924, 924], [2352, 294, 294, 4410, 1806, 1386, 9114, 0, 630, 1680, 4158, 798, 1470, 1470], [294, 4410, 2352, 294, 1806, 1386, 0, 9114, 4158, 798, 630, 1680, 1470, 1470], [1680, 798, 1386, 1386, 546, 3066, 798, 1680, 8778, 1008, 546, 3066, 2562, 2562], [630, 4158, 1806, 1806, 2436, 546, 4158, 630, 84, 8778, 2436, 546, 924, 924], [1386, 1386, 1680, 798, 546, 3066, 1680, 798, 546, 3066, 8778, 1008, 2562, 2562], [1806, 1806, 630, 4158, 2436, 546, 630, 4158, 2436, 546, 84, 8778, 924, 924], [1470, 1470, 1470, 1470, 924, 2562, 1470, 1470, 924, 2562, 924, 2562, 10388, 196], [1470, 1470, 1470, 1470, 924, 2562, 1470, 1470, 924, 2562, 924, 2562, 196, 10388]]⟩
theorem row094_inv : checkMatrix row094 row094_w = true := by decide +kernel
def row095_w : Witness := ⟨[0, 2, 0, 2, 0, 3, 1, 2, 1, 3, 1, 3, 2, 3], 12740, 2829, [[16002, 448, 714, 5544, 2086, 2800, 1596, 5250, 2968, 2506, 2968, 2506, 5194, 1764], [0, 16002, 7644, 714, 7448, 1106, 2058, 2576, 1862, 2968, 1862, 2968, 2324, 2814], [714, 5544, 16002, 448, 2086, 2800, 1596, 5250, 2968, 2506, 2968, 2506, 5194, 1764], [7644, 714, 0, 16002, 7448, 1106, 2058, 2576, 1862, 2968, 1862, 2968, 2324, 2814], [1106, 2800, 1106, 2800, 14630, 1232, 4340, 1722, 2576, 5250, 2576, 5250, 1274, 5684], [7448, 2086, 7448, 2086, 1176, 14630, 686, 4340, 2058, 1596, 2058, 1596, 4284, 854], [2576, 5250, 2576, 5250, 4340, 1722, 14630, 1232, 1106, 2800, 1106, 2800, 5684, 1274], [2058, 1596, 2058, 1596, 686, 4340, 1176, 14630, 7448, 2086, 7448, 2086, 854, 4284], [2968, 2506, 2968, 2506, 1596, 5250, 2086, 2800, 16002, 448, 714, 5544, 1764, 5194], [1862, 2968, 1862, 2968, 2058, 2576, 7448, 1106, 0, 16002, 7644, 714, 2814, 2324], [2968, 2506, 2968, 2506, 1596, 5250, 2086, 2800, 714, 5544, 16002, 448, 1764, 5194], [1862, 2968, 1862, 2968, 2058, 2576, 7448, 1106, 7644, 714, 0, 16002, 2814, 2324], [2814, 1764, 2814, 1764, 854, 5684, 4284, 1274, 2324, 5194, 2324, 5194, 15134, 924], [2324, 5194, 2324, 5194, 4284, 1274, 854, 5684, 2814, 1764, 2814, 1764, 924, 15134]]⟩
theorem row095_inv : checkMatrix row095 row095_w = true := by decide +kernel
def row096_w : Witness := ⟨[0, 1, 0, 2, 0, 2, 1, 3, 1, 3, 2, 3, 2, 3], 1960, 458, [[2198, 238, 168, 378, 168, 378, 1148, 378, 1148, 378, 203, 693, 203, 693], [238, 2198, 1148, 378, 1148, 378, 168, 378, 168, 378, 693, 203, 693, 203], [378, 378, 2464, 126, 112, 910, 308, 518, 308, 518, 833, 343, 833, 343], [1148, 168, 0, 2464, 1176, 112, 588, 308, 588, 308, 378, 378, 378, 378], [378, 378, 112, 910, 2464, 126, 308, 518, 308, 518, 833, 343, 833, 343], [1148, 168, 1176, 112, 0, 2464, 588, 308, 588, 308, 378, 378, 378, 378], [378, 378, 308, 518, 308, 518, 2464, 126, 112, 910, 343, 833, 343, 833], [168, 1148, 588, 308, 588, 308, 0, 2464, 1176, 112, 378, 378, 378, 378], [378, 378, 308, 518, 308, 518, 112, 910, 2464, 126, 343, 833, 343, 833], [168, 1148, 588, 308, 588, 308, 1176, 112, 0, 2464, 378, 378, 378, 378], [203, 693, 378, 343, 378, 343, 378, 833, 378, 833, 2373, 168, 168, 903], [693, 203, 378, 833, 378, 833, 378, 343, 378, 343, 168, 2373, 903, 168], [203, 693, 378, 343, 378, 343, 378, 833, 378, 833, 168, 903, 2373, 168], [693, 203, 378, 833, 378, 833, 378, 343, 378, 343, 903, 168, 168, 2373]]⟩
theorem row096_inv : checkMatrix row096 row096_w = true := by decide +kernel
def row097_w : Witness := ⟨[0, 0, 0, 0, 0, 0, 0, 0], 192, 25, [[224, 0, 28, 28, 28, 28, 28, 28], [0, 224, 28, 28, 28, 28, 28, 28], [28, 28, 224, 0, 28, 28, 28, 28], [28, 28, 0, 224, 28, 28, 28, 28], [28, 28, 28, 28, 224, 0, 28, 28], [28, 28, 28, 28, 0, 224, 28, 28], [28, 28, 28, 28, 28, 28, 224, 0], [28, 28, 28, 28, 28, 28, 0, 224]]⟩
theorem row097_inv : checkMatrix row097 row097_w = true := by decide +kernel
def row098_w : Witness := ⟨[0, 1, 0, 2, 0, 3, 1, 2, 1, 4, 2, 4, 3, 4, 3, 4], 267520, 59641, [[323296, 7616, 13536, 92096, 33136, 52896, 159776, 18976, 154416, 29696, 69936, 57856, 34656, 69616, 34656, 69616], [2816, 323296, 157696, 13536, 151696, 25536, 14656, 85056, 27216, 59936, 69456, 45856, 80256, 42256, 80256, 42256], [13536, 92096, 323296, 7616, 33136, 52896, 18976, 159776, 69936, 57856, 154416, 29696, 34656, 69616, 34656, 69616], [157696, 13536, 2816, 323296, 151696, 25536, 85056, 14656, 69456, 45856, 27216, 59936, 80256, 42256, 80256, 42256], [25536, 52896, 25536, 52896, 303696, 31616, 43776, 43776, 17936, 95456, 17936, 95456, 159296, 48336, 159296, 48336], [151696, 33136, 151696, 33136, 16416, 303696, 72656, 72656, 95456, 27056, 95456, 27056, 17936, 52896, 17936, 52896], [85056, 18976, 14656, 159776, 72656, 43776, 327296, 3456, 27536, 67936, 154256, 25696, 49856, 60496, 49856, 60496], [14656, 159776, 85056, 18976, 72656, 43776, 3456, 327296, 154256, 25696, 27536, 67936, 49856, 60496, 49856, 60496], [59936, 29696, 45856, 57856, 27056, 95456, 25696, 67936, 314736, 24896, 19056, 123456, 52896, 112176, 52896, 112176], [27216, 154416, 69456, 69936, 95456, 17936, 154256, 27536, 10656, 314736, 95136, 19056, 48336, 34656, 48336, 34656], [45856, 57856, 59936, 29696, 27056, 95456, 67936, 25696, 19056, 123456, 314736, 24896, 52896, 112176, 52896, 112176], [69456, 69936, 27216, 154416, 95456, 17936, 27536, 154256, 95136, 19056, 10656, 314736, 48336, 34656, 48336, 34656], [42256, 69616, 42256, 69616, 52896, 48336, 60496, 60496, 34656, 112176, 34656, 112176, 336528, 11552, 15504, 118560], [80256, 34656, 80256, 34656, 17936, 159296, 49856, 49856, 48336, 52896, 48336, 52896, 0, 336528, 160512, 15504], [42256, 69616, 42256, 69616, 52896, 48336, 60496, 60496, 34656, 112176, 34656, 112176, 15504, 118560, 336528, 11552], [80256, 34656, 80256, 34656, 17936, 159296, 49856, 49856, 48336, 52896, 48336, 52896, 160512, 15504, 0, 336528]]⟩
theorem row098_inv : checkMatrix row098 row098_w = true := by decide +kernel
def row099_w : Witness := ⟨[0, 1, 0, 1, 0, 1, 1, 1, 1, 1], 1540, 329, [[1834, 168, 154, 448, 154, 448, 406, 406, 406, 406], [0, 1834, 840, 154, 840, 154, 252, 252, 252, 252], [154, 448, 1834, 168, 154, 448, 406, 406, 406, 406], [840, 154, 0, 1834, 840, 154, 252, 252, 252, 252], [154, 448, 154, 448, 1834, 168, 406, 406, 406, 406], [840, 154, 840, 154, 0, 1834, 252, 252, 252, 252], [252, 406, 252, 406, 252, 406, 1968, 120, 384, 384], [252, 406, 252, 406, 252, 406, 120, 1968, 384, 384], [252, 406, 252, 406, 252, 406, 384, 384, 1968, 120], [252, 406, 252, 406, 252, 406, 384, 384, 120, 1968]]⟩
theorem row099_inv : checkMatrix row099 row099_w = true := by decide +kernel
def row100_w : Witness := ⟨[0, 1, 0, 2, 0, 2, 1, 2, 1, 2, 2, 2], 1440, 325, [[1672, 88, 100, 352, 100, 352, 820, 208, 820, 208, 310, 310], [88, 1672, 820, 208, 820, 208, 100, 352, 100, 352, 310, 310], [208, 352, 1740, 168, 140, 488, 220, 472, 220, 472, 430, 430], [820, 100, 0, 1740, 800, 140, 400, 220, 400, 220, 250, 250], [208, 352, 140, 488, 1740, 168, 220, 472, 220, 472, 430, 430], [820, 100, 800, 140, 0, 1740, 400, 220, 400, 220, 250, 250], [352, 208, 220, 472, 220, 472, 1740, 168, 140, 488, 430, 430], [100, 820, 400, 220, 400, 220, 0, 1740, 800, 140, 250, 250], [352, 208, 220, 472, 220, 472, 140, 488, 1740, 168, 430, 430], [100, 820, 400, 220, 400, 220, 800, 140, 0, 1740, 250, 250], [310, 310, 250, 430, 250, 430, 250, 430, 250, 430, 1900, 100], [310, 310, 250, 430, 250, 430, 250, 430, 250, 430, 100, 1900]]⟩
theorem row100_inv : checkMatrix row100 row100_w = true := by decide +kernel
def row101_w : Witness := ⟨[0, 1, 0, 1, 0, 1, 0, 1, 1, 1], 1400, 256, [[1640, 80, 140, 380, 140, 380, 140, 380, 340, 340], [0, 1640, 500, 140, 500, 140, 500, 140, 200, 200], [140, 380, 1640, 80, 140, 380, 140, 380, 340, 340], [500, 140, 0, 1640, 500, 140, 500, 140, 200, 200], [140, 380, 140, 380, 1640, 80, 140, 380, 340, 340], [500, 140, 500, 140, 0, 1640, 500, 140, 200, 200], [140, 380, 140, 380, 140, 380, 1640, 80, 340, 340], [500, 140, 500, 140, 500, 140, 0, 1640, 200, 200], [200, 340, 200, 340, 200, 340, 200, 340, 1775, 25], [200, 340, 200, 340, 200, 340, 200, 340, 25, 1775]]⟩
theorem row101_inv : checkMatrix row101 row101_w = true := by decide +kernel
def row102_w : Witness := ⟨[0, 2, 0, 2, 0, 2, 1, 2, 1, 2, 1, 2], 216, 41, [[258, 12, 18, 60, 18, 60, 38, 56, 38, 56, 38, 56], [0, 258, 120, 18, 120, 18, 20, 38, 20, 38, 20, 38], [18, 60, 258, 12, 18, 60, 38, 56, 38, 56, 38, 56], [120, 18, 0, 258, 120, 18, 20, 38, 20, 38, 20, 38], [18, 60, 18, 60, 258, 12, 38, 56, 38, 56, 38, 56], [120, 18, 120, 18, 0, 258, 20, 38, 20, 38, 20, 38], [38, 56, 38, 56, 38, 56, 258, 12, 18, 60, 18, 60], [20, 38, 20, 38, 20, 38, 0, 258, 120, 18, 120, 18], [38, 56, 38, 56, 38, 56, 18, 60, 258, 12, 18, 60], [20, 38, 20, 38, 20, 38, 120, 18, 0, 258, 120, 18], [38, 56, 38, 56, 38, 56, 18, 60, 18, 60, 258, 12], [20, 38, 20, 38, 20, 38, 120, 18, 120, 18, 0, 258]]⟩
theorem row102_inv : checkMatrix row102 row102_w = true := by decide +kernel
def row103_w : Witness := ⟨[0, 1, 0, 2, 0, 3, 1, 2, 1, 4, 2, 5, 3, 4, 3, 5, 4, 5], 180, 37, [[216, 0, 8, 56, 18, 36, 104, 8, 102, 12, 46, 28, 18, 54, 26, 38, 50, 26], [0, 216, 104, 8, 102, 12, 8, 56, 18, 36, 46, 28, 54, 18, 50, 26, 26, 38], [8, 56, 216, 0, 18, 36, 8, 104, 46, 28, 102, 12, 26, 38, 18, 54, 26, 50], [104, 8, 0, 216, 102, 12, 56, 8, 46, 28, 18, 36, 50, 26, 54, 18, 38, 26], [12, 36, 12, 36, 206, 8, 28, 28, 10, 64, 10, 64, 102, 18, 102, 18, 46, 46], [102, 18, 102, 18, 8, 206, 46, 46, 64, 10, 64, 10, 12, 36, 12, 36, 28, 28], [56, 8, 8, 104, 46, 28, 216, 0, 18, 36, 102, 12, 38, 26, 26, 50, 18, 54], [8, 104, 56, 8, 46, 28, 0, 216, 102, 12, 18, 36, 26, 50, 38, 26, 54, 18], [36, 12, 28, 28, 10, 64, 12, 36, 206, 8, 10, 64, 18, 102, 46, 46, 102, 18], [18, 102, 46, 46, 64, 10, 102, 18, 8, 206, 64, 10, 36, 12, 28, 28, 12, 36], [28, 28, 36, 12, 10, 64, 36, 12, 10, 64, 206, 8, 46, 46, 18, 102, 18, 102], [46, 46, 18, 102, 64, 10, 18, 102, 64, 10, 8, 206, 28, 28, 36, 12, 36, 12], [18, 54, 26, 38, 36, 18, 50, 26, 12, 102, 28, 46, 216, 0, 8, 56, 104, 8], [54, 18, 50, 26, 12, 102, 26, 38, 36, 18, 28, 46, 0, 216, 104, 8, 8, 56], [26, 38, 18, 54, 36, 18, 26, 50, 28, 46, 12, 102, 8, 56, 216, 0, 8, 104], [50, 26, 54, 18, 12, 102, 38, 26, 28, 46, 36, 18, 104, 8, 0, 216, 56, 8], [38, 26, 26, 50, 28, 46, 18, 54, 36, 18, 12, 102, 56, 8, 8, 104, 216, 0], [26, 50, 38, 26, 28, 46, 54, 18, 12, 102, 36, 18, 8, 104, 56, 8, 0, 216]]⟩
theorem row103_inv : checkMatrix row103 row103_w = true := by decide +kernel
def row104_w : Witness := ⟨[0, 1, 0, 2, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3], 9996, 2295, [[11718, 840, 1134, 2016, 714, 2856, 5922, 1554, 5922, 1554, 1218, 2730, 1218, 2730], [448, 11718, 5740, 1134, 5712, 1190, 728, 2436, 728, 2436, 3080, 1848, 3080, 1848], [1134, 2016, 11718, 840, 714, 2856, 1218, 2730, 1218, 2730, 5922, 1554, 5922, 1554], [5740, 1134, 448, 11718, 5712, 1190, 3080, 1848, 3080, 1848, 728, 2436, 728, 2436], [1190, 2856, 1190, 2856, 12138, 952, 1666, 3570, 1666, 3570, 1666, 3570, 1666, 3570], [5712, 714, 5712, 714, 0, 12138, 2856, 1428, 2856, 1428, 2856, 1428, 2856, 1428], [2436, 1554, 1848, 2730, 1428, 3570, 12348, 840, 924, 3696, 1932, 3444, 1932, 3444], [728, 5922, 3080, 1218, 2856, 1666, 112, 12348, 5824, 924, 1792, 1932, 1792, 1932], [2436, 1554, 1848, 2730, 1428, 3570, 924, 3696, 12348, 840, 1932, 3444, 1932, 3444], [728, 5922, 3080, 1218, 2856, 1666, 5824, 924, 112, 12348, 1792, 1932, 1792, 1932], [1848, 2730, 2436, 1554, 1428, 3570, 1932, 3444, 1932, 3444, 12348, 840, 924, 3696], [3080, 1218, 728, 5922, 2856, 1666, 1792, 1932, 1792, 1932, 112, 12348, 5824, 924], [1848, 2730, 2436, 1554, 1428, 3570, 1932, 3444, 1932, 3444, 924, 3696, 12348, 840], [3080, 1218, 728, 5922, 2856, 1666, 1792, 1932, 1792, 1932, 5824, 924, 112, 12348]]⟩
theorem row104_inv : checkMatrix row104 row104_w = true := by decide +kernel
def row105_w : Witness := ⟨[0, 1, 0, 2, 0, 2, 1, 2, 1, 2, 1, 2], 13860, 3113, [[16203, 1188, 1188, 3498, 1188, 3498, 5808, 2343, 5808, 2343, 5808, 2343], [726, 16203, 7887, 1881, 7887, 1881, 1419, 3498, 1419, 3498, 1419, 3498], [1881, 3498, 16962, 1056, 1122, 5016, 2574, 4653, 2574, 4653, 2574, 4653], [7887, 1188, 0, 16962, 7920, 1122, 3036, 2343, 3036, 2343, 3036, 2343], [1881, 3498, 1122, 5016, 16962, 1056, 2574, 4653, 2574, 4653, 2574, 4653], [7887, 1188, 7920, 1122, 0, 16962, 3036, 2343, 3036, 2343, 3036, 2343], [3498, 2343, 2343, 4653, 2343, 4653, 17043, 978, 1923, 4758, 1923, 4758], [1419, 5808, 3036, 2574, 3036, 2574, 600, 17043, 5640, 1923, 5640, 1923], [3498, 2343, 2343, 4653, 2343, 4653, 1923, 4758, 17043, 978, 1923, 4758], [1419, 5808, 3036, 2574, 3036, 2574, 5640, 1923, 600, 17043, 5640, 1923], [3498, 2343, 2343, 4653, 2343, 4653, 1923, 4758, 1923, 4758, 17043, 978], [1419, 5808, 3036, 2574, 3036, 2574, 5640, 1923, 5640, 1923, 600, 17043]]⟩
theorem row105_inv : checkMatrix row105 row105_w = true := by decide +kernel
def row106_w : Witness := ⟨[0, 1, 0, 1, 0, 1, 0, 1, 0, 1], 300, 49, [[350, 0, 30, 80, 30, 80, 30, 80, 30, 80], [0, 350, 80, 30, 80, 30, 80, 30, 80, 30], [30, 80, 350, 0, 30, 80, 30, 80, 30, 80], [80, 30, 0, 350, 80, 30, 80, 30, 80, 30], [30, 80, 30, 80, 350, 0, 30, 80, 30, 80], [80, 30, 80, 30, 0, 350, 80, 30, 80, 30], [30, 80, 30, 80, 30, 80, 350, 0, 30, 80], [80, 30, 80, 30, 80, 30, 0, 350, 80, 30], [30, 80, 30, 80, 30, 80, 30, 80, 350, 0], [80, 30, 80, 30, 80, 30, 80, 30, 0, 350]]⟩
theorem row106_inv : checkMatrix row106 row106_w = true := by decide +kernel
def row107_w : Witness := ⟨[0, 1, 0, 1, 0, 2, 0, 2, 1, 2, 1, 2], 144, 25, [[168, 0, 6, 54, 15, 27, 15, 27, 51, 15, 51, 15], [0, 168, 54, 6, 51, 15, 51, 15, 15, 27, 15, 27], [6, 54, 168, 0, 15, 27, 15, 27, 51, 15, 51, 15], [54, 6, 0, 168, 51, 15, 51, 15, 15, 27, 15, 27], [15, 27, 15, 27, 168, 0, 6, 54, 15, 51, 15, 51], [51, 15, 51, 15, 0, 168, 54, 6, 27, 15, 27, 15], [15, 27, 15, 27, 6, 54, 168, 0, 15, 51, 15, 51], [51, 15, 51, 15, 54, 6, 0, 168, 27, 15, 27, 15], [27, 15, 27, 15, 15, 51, 15, 51, 168, 0, 6, 54], [15, 51, 15, 51, 27, 15, 27, 15, 0, 168, 54, 6], [27, 15, 27, 15, 15, 51, 15, 51, 6, 54, 168, 0], [15, 51, 15, 51, 27, 15, 27, 15, 54, 6, 0, 168]]⟩
theorem row107_inv : checkMatrix row107 row107_w = true := by decide +kernel
def row108_w : Witness := ⟨[0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 3, 2, 3], 23520, 4908, [[27748, 308, 1428, 5908, 1428, 5908, 13188, 1988, 13188, 1988, 4788, 4788, 4788, 4788], [308, 27748, 13188, 1988, 13188, 1988, 1428, 5908, 1428, 5908, 4788, 4788, 4788, 4788], [1988, 5908, 27804, 1316, 1932, 6020, 1932, 9940, 4284, 5236, 9408, 3528, 9408, 3528], [13188, 1428, 0, 27804, 12936, 1932, 7056, 1932, 5880, 4284, 2478, 5418, 2478, 5418], [1988, 5908, 1932, 6020, 27804, 1316, 4284, 5236, 1932, 9940, 3528, 9408, 3528, 9408], [13188, 1428, 12936, 1932, 0, 27804, 5880, 4284, 7056, 1932, 5418, 2478, 5418, 2478], [5908, 1988, 1932, 9940, 4284, 5236, 27804, 1316, 1932, 6020, 9408, 3528, 9408, 3528], [1428, 13188, 7056, 1932, 5880, 4284, 0, 27804, 12936, 1932, 2478, 5418, 2478, 5418], [5908, 1988, 4284, 5236, 1932, 9940, 1932, 6020, 27804, 1316, 3528, 9408, 3528, 9408], [1428, 13188, 5880, 4284, 7056, 1932, 12936, 1932, 0, 27804, 5418, 2478, 5418, 2478], [4788, 4788, 5418, 3528, 2478, 9408, 5418, 3528, 2478, 9408, 28623, 693, 2163, 9513], [4788, 4788, 2478, 9408, 5418, 3528, 2478, 9408, 5418, 3528, 693, 28623, 9513, 2163], [4788, 4788, 5418, 3528, 2478, 9408, 5418, 3528, 2478, 9408, 2163, 9513, 28623, 693], [4788, 4788, 2478, 9408, 5418, 3528, 2478, 9408, 5418, 3528, 9513, 2163, 693, 28623]]⟩
theorem row108_inv : checkMatrix row108 row108_w = true := by decide +kernel
def row109_w : Witness := ⟨[0, 1, 0, 2, 0, 4, 1, 3, 1, 4, 2, 3, 2, 4, 3, 4], 1344, 291, [[1588, 40, 116, 296, 84, 360, 776, 116, 768, 132, 136, 436, 192, 324, 372, 264], [40, 1588, 776, 116, 768, 132, 116, 296, 84, 360, 436, 136, 372, 264, 192, 324], [116, 296, 1588, 40, 84, 360, 136, 436, 192, 324, 776, 116, 768, 132, 372, 264], [776, 116, 40, 1588, 768, 132, 436, 136, 372, 264, 116, 296, 84, 360, 192, 324], [132, 360, 132, 360, 1620, 72, 264, 324, 144, 564, 264, 324, 144, 564, 180, 552], [768, 84, 768, 84, 0, 1620, 372, 192, 396, 144, 372, 192, 396, 144, 288, 180], [296, 116, 136, 436, 192, 324, 1588, 40, 84, 360, 116, 776, 372, 264, 768, 132], [116, 776, 436, 136, 372, 264, 40, 1588, 768, 132, 296, 116, 192, 324, 84, 360], [360, 132, 264, 324, 144, 564, 132, 360, 1620, 72, 324, 264, 180, 552, 144, 564], [84, 768, 372, 192, 396, 144, 768, 84, 0, 1620, 192, 372, 288, 180, 396, 144], [136, 436, 296, 116, 192, 324, 116, 776, 372, 264, 1588, 40, 84, 360, 768, 132], [436, 136, 116, 776, 372, 264, 296, 116, 192, 324, 40, 1588, 768, 132, 84, 360], [264, 324, 360, 132, 144, 564, 324, 264, 180, 552, 132, 360, 1620, 72, 144, 564], [372, 192, 84, 768, 396, 144, 192, 372, 288, 180, 768, 84, 0, 1620, 396, 144], [324, 264, 324, 264, 180, 552, 360, 132, 144, 564, 360, 132, 144, 564, 1620, 72], [192, 372, 192, 372, 288, 180, 84, 768, 396, 144, 84, 768, 396, 144, 0, 1620]]⟩
theorem row109_inv : checkMatrix row109 row109_w = true := by decide +kernel
def row110_w : Witness := ⟨[0, 1, 0, 2, 0, 3, 1, 4, 1, 5, 2, 4, 2, 5, 3, 4, 3, 5], 36, 7, [[42, 0, 2, 8, 2, 8, 20, 2, 20, 2, 4, 10, 4, 10, 4, 10, 4, 10], [0, 42, 20, 2, 20, 2, 2, 8, 2, 8, 10, 4, 10, 4, 10, 4, 10, 4], [2, 8, 42, 0, 2, 8, 4, 10, 4, 10, 20, 2, 20, 2, 4, 10, 4, 10], [20, 2, 0, 42, 20, 2, 10, 4, 10, 4, 2, 8, 2, 8, 10, 4, 10, 4], [2, 8, 2, 8, 42, 0, 4, 10, 4, 10, 4, 10, 4, 10, 20, 2, 20, 2], [20, 2, 20, 2, 0, 42, 10, 4, 10, 4, 10, 4, 10, 4, 2, 8, 2, 8], [8, 2, 4, 10, 4, 10, 42, 0, 2, 8, 2, 20, 10, 4, 2, 20, 10, 4], [2, 20, 10, 4, 10, 4, 0, 42, 20, 2, 8, 2, 4, 10, 8, 2, 4, 10], [8, 2, 4, 10, 4, 10, 2, 8, 42, 0, 10, 4, 2, 20, 10, 4, 2, 20], [2, 20, 10, 4, 10, 4, 20, 2, 0, 42, 4, 10, 8, 2, 4, 10, 8, 2], [4, 10, 8, 2, 4, 10, 2, 20, 10, 4, 42, 0, 2, 8, 2, 20, 10, 4], [10, 4, 2, 20, 10, 4, 8, 2, 4, 10, 0, 42, 20, 2, 8, 2, 4, 10], [4, 10, 8, 2, 4, 10, 10, 4, 2, 20, 2, 8, 42, 0, 10, 4, 2, 20], [10, 4, 2, 20, 10, 4, 4, 10, 8, 2, 20, 2, 0, 42, 4, 10, 8, 2], [4, 10, 4, 10, 8, 2, 2, 20, 10, 4, 2, 20, 10, 4, 42, 0, 2, 8], [10, 4, 10, 4, 2, 20, 8, 2, 4, 10, 8, 2, 4, 10, 0, 42, 20, 2], [4, 10, 4, 10, 8, 2, 10, 4, 2, 20, 10, 4, 2, 20, 2, 8, 42, 0], [10, 4, 10, 4, 2, 20, 4, 10, 8, 2, 4, 10, 8, 2, 20, 2, 0, 42]]⟩
theorem row110_inv : checkMatrix row110 row110_w = true := by decide +kernel
end Kemeny.Bounds
end InvPart5Source
noncomputable section SmallPart5Source
namespace Kemeny.Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem row089_small : (shortMax row089 && shortMin row089) = true := by decide +kernel
theorem row090_small : (shortMax row090 && shortMin row090) = true := by decide +kernel
theorem row091_small : (shortMax row091 && shortMin row091) = true := by decide +kernel
theorem row092_small : (shortMax row092 && shortMin row092) = true := by decide +kernel
theorem row093_small : (shortMax row093 && shortMin row093) = true := by decide +kernel
theorem row094_small : (shortMax row094 && shortMin row094) = true := by decide +kernel
theorem row095_small : (shortMax row095 && shortMin row095) = true := by decide +kernel
theorem row096_small : (shortMax row096 && shortMin row096) = true := by decide +kernel
theorem row097_small : (shortMax row097 && shortMin row097) = true := by decide +kernel
theorem row098_small : (shortMax row098 && shortMin row098) = true := by decide +kernel
theorem row099_small : (shortMax row099 && shortMin row099) = true := by decide +kernel
theorem row100_small : (shortMax row100 && shortMin row100) = true := by decide +kernel
theorem row101_small : (shortMax row101 && shortMin row101) = true := by decide +kernel
theorem row102_small : (shortMax row102 && shortMin row102) = true := by decide +kernel
theorem row103_small : (shortMax row103 && shortMin row103) = true := by decide +kernel
theorem row104_small : (shortMax row104 && shortMin row104) = true := by decide +kernel
theorem row105_small : (shortMax row105 && shortMin row105) = true := by decide +kernel
theorem row106_small : (shortMax row106 && shortMin row106) = true := by decide +kernel
theorem row107_small : (shortMax row107 && shortMin row107) = true := by decide +kernel
theorem row108_small : (shortMax row108 && shortMin row108) = true := by decide +kernel
theorem row109_small : (shortMax row109 && shortMin row109) = true := by decide +kernel
theorem row110_small : (shortMax row110 && shortMin row110) = true := by decide +kernel
end Kemeny.Bounds
end SmallPart5Source
noncomputable section CheckedRowsSource
namespace Kemeny.Four
open Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def ids : List (ℕ × List ℕ) := [
  (1000112132234354455, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 4, 5, 5]),
  (10001121422333444, [0, 0, 0, 1, 1, 2, 1, 4, 2, 2, 3, 3, 3, 4, 4, 4]),
  (1000112122334354455, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 4, 5, 5]),
  (100021113222333, [0, 0, 0, 2, 1, 1, 1, 3, 2, 2, 2, 3, 3, 3]),
  (10004111422243334, [0, 0, 0, 4, 1, 1, 1, 4, 2, 2, 2, 4, 3, 3, 3, 4]),
  (10001121224333444, [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 3, 3, 4, 4, 4]),
  (1000112122334344555, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 5, 5, 5]),
  (100031113222333, [0, 0, 0, 3, 1, 1, 1, 3, 2, 2, 2, 3, 3, 3]),
  (10001141422243334, [0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 4, 3, 3, 3, 4]),
  (1000112132324354455, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 4, 5, 5]),
  (10001141422233434, [0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 3, 3, 4, 3, 4]),
  (100011313222333, [0, 0, 0, 1, 1, 3, 1, 3, 2, 2, 2, 3, 3, 3]),
  (1000211122222, [0, 0, 0, 2, 1, 1, 1, 2, 2, 2, 2, 2]),
  (100021113232323, [0, 0, 0, 2, 1, 1, 1, 3, 2, 3, 2, 3, 2, 3]),
  (1000112132324344555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 5, 5, 5]),
  (10001121424243334, [0, 0, 0, 1, 1, 2, 1, 4, 2, 4, 2, 4, 3, 3, 3, 4]),
  (100031113232323, [0, 0, 0, 3, 1, 1, 1, 3, 2, 3, 2, 3, 2, 3]),
  (10001121423243344, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 4, 3, 3, 4, 4]),
  (1000112132424343555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 5, 5, 5]),
  (10001121322343444, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 4, 4, 4]),
  (100021112232333, [0, 0, 0, 2, 1, 1, 1, 2, 2, 3, 2, 3, 3, 3]),
  (10004111423232434, [0, 0, 0, 4, 1, 1, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4]),
  (100011213223333, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 3, 3, 3]),
  (1000112132234354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 5, 4, 5]),
  (10001121422343434, [0, 0, 0, 1, 1, 2, 1, 4, 2, 2, 3, 4, 3, 4, 3, 4]),
  (100021213132233, [0, 0, 0, 2, 1, 2, 1, 3, 1, 3, 2, 2, 3, 3]),
  (10001121223343444, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 4]),
  (1000111122222, [0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2]),
  (10004121213233444, [0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 3, 3, 4, 4, 4]),
  (100011212233333, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 3, 3, 3]),
  (1000112122334354545, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 5, 4, 5]),
  (100021313132223, [0, 0, 0, 2, 1, 3, 1, 3, 1, 3, 2, 2, 2, 3]),
  (10001121224343434, [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4]),
  (100011212232333, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 3]),
  (1000211121222, [0, 0, 0, 2, 1, 1, 1, 2, 1, 2, 2, 2]),
  (100011213222333, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 2, 3, 3, 3]),
  (10001121323243444, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 4]),
  (100021212132333, [0, 0, 0, 2, 1, 2, 1, 2, 1, 3, 2, 3, 3, 3]),
  (10001141423232434, [0, 0, 0, 1, 1, 4, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4]),
  (10001121423233444, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 3, 3, 4, 4, 4]),
  (100031212132333, [0, 0, 0, 3, 1, 2, 1, 2, 1, 3, 2, 3, 3, 3]),
  (1000112132324354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5]),
  (10004121213243434, [0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 4, 3, 4, 3, 4]),
  (1000112121222, [0, 0, 0, 1, 1, 2, 1, 2, 1, 2, 2, 2]),
  (100011213232333, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 3, 3, 3]),
  (1000112122222, [0, 0, 0, 1, 1, 2, 1, 2, 2, 2, 2, 2]),
  (1000112132424353545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 5, 3, 5, 4, 5]),
  (100011313232323, [0, 0, 0, 1, 1, 3, 1, 3, 2, 3, 2, 3, 2, 3]),
  (10001111111, [0, 0, 0, 1, 1, 1, 1, 1, 1, 1]),
  (10001121423243434, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4]),
  (100021213132323, [0, 0, 0, 2, 1, 2, 1, 3, 1, 3, 2, 3, 2, 3]),
  (1000212121222, [0, 0, 0, 2, 1, 2, 1, 2, 1, 2, 2, 2]),
  (100011213232323, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 3, 2, 3]),
  (1000112132425343545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5]),
  (10004121314232434, [0, 0, 0, 4, 1, 2, 1, 3, 1, 4, 2, 3, 2, 4, 3, 4]),
  (10001121324243434, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 4]),
  (100031213132323, [0, 0, 0, 3, 1, 2, 1, 3, 1, 3, 2, 3, 2, 3]),
  (1000212121212, [0, 0, 0, 2, 1, 2, 1, 2, 1, 2, 1, 2]),
  (101020213132233, [0, 1, 0, 2, 0, 2, 1, 3, 1, 3, 2, 2, 3, 3]),
  (1010102112222, [0, 1, 0, 1, 0, 2, 1, 1, 2, 2, 2, 2]),
  (10101021223343444, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 4]),
  (1000102111222, [0, 0, 0, 1, 0, 2, 1, 1, 1, 2, 2, 2]),
  (102020212131333, [0, 2, 0, 2, 0, 2, 1, 2, 1, 3, 1, 3, 3, 3]),
  (1000101121222, [0, 0, 0, 1, 0, 1, 1, 2, 1, 2, 2, 2]),
  (10000011111, [0, 0, 0, 0, 0, 1, 1, 1, 1, 1]),
  (101010212233333, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 3, 3, 3]),
  (1010102122334354545, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 5, 4, 5]),
  (101020312132233, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 2, 3, 3]),
  (101010213222333, [0, 1, 0, 1, 0, 2, 1, 3, 2, 2, 2, 3, 3, 3]),
  (1010101122222, [0, 1, 0, 1, 0, 1, 1, 2, 2, 2, 2, 2]),
  (10101021224343434, [0, 1, 0, 1, 0, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4]),
  (101010212232333, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 2, 3, 3, 3]),
  (102020213131323, [0, 2, 0, 2, 0, 2, 1, 3, 1, 3, 1, 3, 2, 3]),
  (10101021323243444, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 4]),
  (10101021423233444, [0, 1, 0, 1, 0, 2, 1, 4, 2, 3, 2, 3, 3, 4, 4, 4]),
  (10001011111, [0, 0, 0, 1, 0, 1, 1, 1, 1, 1]),
  (1010202111222, [0, 1, 0, 2, 0, 2, 1, 1, 1, 2, 2, 2]),
  (10101041423232434, [0, 1, 0, 1, 0, 4, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4]),
  (1020202111212, [0, 2, 0, 2, 0, 2, 1, 1, 1, 2, 1, 2]),
  (101020212132333, [0, 1, 0, 2, 0, 2, 1, 2, 1, 3, 2, 3, 3, 3]),
  (1010102132324354545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5]),
  (1000102121212, [0, 0, 0, 1, 0, 2, 1, 2, 1, 2, 1, 2]),
  (10102031213243444, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 4, 3, 4, 4, 4]),
  (102020312121333, [0, 2, 0, 2, 0, 3, 1, 2, 1, 2, 1, 3, 3, 3]),
  (1010102132424353545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 4, 3, 5, 3, 5, 4, 5]),
  (1010102122222, [0, 1, 0, 1, 0, 2, 1, 2, 2, 2, 2, 2]),
  (101010213232333, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 3, 3, 3]),
  (101010313232323, [0, 1, 0, 1, 0, 3, 1, 3, 2, 3, 2, 3, 2, 3]),
  (10001010111, [0, 0, 0, 1, 0, 1, 0, 1, 1, 1]),
  (10101021423243434, [0, 1, 0, 1, 0, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4]),
  (101010213232323, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 3, 2, 3]),
  (1010102132425343545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5]),
  (10101021324243434, [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 4]),
  (1010102121222, [0, 1, 0, 1, 0, 2, 1, 2, 1, 2, 2, 2]),
  (101020312132333, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 3, 3, 3]),
  (102020312131323, [0, 2, 0, 2, 0, 3, 1, 2, 1, 3, 1, 3, 2, 3]),
  (101020213132323, [0, 1, 0, 2, 0, 2, 1, 3, 1, 3, 2, 3, 2, 3]),
  (100000000, [0, 0, 0, 0, 0, 0, 0, 0]),
  (10102031214243434, [0, 1, 0, 2, 0, 3, 1, 2, 1, 4, 2, 4, 3, 4, 3, 4]),
  (10101011111, [0, 1, 0, 1, 0, 1, 1, 1, 1, 1]),
  (1010202121222, [0, 1, 0, 2, 0, 2, 1, 2, 1, 2, 2, 2]),
  (10101010111, [0, 1, 0, 1, 0, 1, 0, 1, 1, 1]),
  (1020202121212, [0, 2, 0, 2, 0, 2, 1, 2, 1, 2, 1, 2]),
  (1010203121425343545, [0, 1, 0, 2, 0, 3, 1, 2, 1, 4, 2, 5, 3, 4, 3, 5, 4, 5]),
  (101020313132323, [0, 1, 0, 2, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3]),
  (1010202121212, [0, 1, 0, 2, 0, 2, 1, 2, 1, 2, 1, 2]),
  (10101010101, [0, 1, 0, 1, 0, 1, 0, 1, 0, 1]),
  (1010102021212, [0, 1, 0, 1, 0, 2, 0, 2, 1, 2, 1, 2]),
  (101020312132323, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 3, 2, 3]),
  (10102041314232434, [0, 1, 0, 2, 0, 4, 1, 3, 1, 4, 2, 3, 2, 4, 3, 4]),
  (1010203141524253435, [0, 1, 0, 2, 0, 3, 1, 4, 1, 5, 2, 4, 2, 5, 3, 4, 3, 5])
]
def Verified (d : ℕ × List ℕ) :=
  ∃ (r : Row) (w : Witness), r.tag = d.1 ∧ w.tails = d.2 ∧ check r = true ∧
    checkMatrix r w = true ∧ (shortMax r && shortMin r) = true
theorem recordCount : ids.length = 111 ∧ (ids.map Prod.fst).Nodup ∧
    (ids.map (fun d => d.2.length / 2)).sum = 804 := by decide +kernel
private theorem combine {a : ℕ × List ℕ} {s : List (ℕ × List ℕ)} (h : Verified a)
    (t : ∀ k ∈ s, Verified k) : ∀ k ∈ a :: s, Verified k := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl|e
  · exact h
  exact t k e
theorem checked : ∀ d ∈ ids, Verified d := by
  unfold ids
  refine combine ⟨row000,row000_w,rfl,rfl,row000_ok,row000_inv,row000_small⟩ ?_
  refine combine ⟨row001,row001_w,rfl,rfl,row001_ok,row001_inv,row001_small⟩ ?_
  refine combine ⟨row002,row002_w,rfl,rfl,row002_ok,row002_inv,row002_small⟩ ?_
  refine combine ⟨row003,row003_w,rfl,rfl,row003_ok,row003_inv,row003_small⟩ ?_
  refine combine ⟨row004,row004_w,rfl,rfl,row004_ok,row004_inv,row004_small⟩ ?_
  refine combine ⟨row005,row005_w,rfl,rfl,row005_ok,row005_inv,row005_small⟩ ?_
  refine combine ⟨row006,row006_w,rfl,rfl,row006_ok,row006_inv,row006_small⟩ ?_
  refine combine ⟨row007,row007_w,rfl,rfl,row007_ok,row007_inv,row007_small⟩ ?_
  refine combine ⟨row008,row008_w,rfl,rfl,row008_ok,row008_inv,row008_small⟩ ?_
  refine combine ⟨row009,row009_w,rfl,rfl,row009_ok,row009_inv,row009_small⟩ ?_
  refine combine ⟨row010,row010_w,rfl,rfl,row010_ok,row010_inv,row010_small⟩ ?_
  refine combine ⟨row011,row011_w,rfl,rfl,row011_ok,row011_inv,row011_small⟩ ?_
  refine combine ⟨row012,row012_w,rfl,rfl,row012_ok,row012_inv,row012_small⟩ ?_
  refine combine ⟨row013,row013_w,rfl,rfl,row013_ok,row013_inv,row013_small⟩ ?_
  refine combine ⟨row014,row014_w,rfl,rfl,row014_ok,row014_inv,row014_small⟩ ?_
  refine combine ⟨row015,row015_w,rfl,rfl,row015_ok,row015_inv,row015_small⟩ ?_
  refine combine ⟨row016,row016_w,rfl,rfl,row016_ok,row016_inv,row016_small⟩ ?_
  refine combine ⟨row017,row017_w,rfl,rfl,row017_ok,row017_inv,row017_small⟩ ?_
  refine combine ⟨row018,row018_w,rfl,rfl,row018_ok,row018_inv,row018_small⟩ ?_
  refine combine ⟨row019,row019_w,rfl,rfl,row019_ok,row019_inv,row019_small⟩ ?_
  refine combine ⟨row020,row020_w,rfl,rfl,row020_ok,row020_inv,row020_small⟩ ?_
  refine combine ⟨row021,row021_w,rfl,rfl,row021_ok,row021_inv,row021_small⟩ ?_
  refine combine ⟨row022,row022_w,rfl,rfl,row022_ok,row022_inv,row022_small⟩ ?_
  refine combine ⟨row023,row023_w,rfl,rfl,row023_ok,row023_inv,row023_small⟩ ?_
  refine combine ⟨row024,row024_w,rfl,rfl,row024_ok,row024_inv,row024_small⟩ ?_
  refine combine ⟨row025,row025_w,rfl,rfl,row025_ok,row025_inv,row025_small⟩ ?_
  refine combine ⟨row026,row026_w,rfl,rfl,row026_ok,row026_inv,row026_small⟩ ?_
  refine combine ⟨row027,row027_w,rfl,rfl,row027_ok,row027_inv,row027_small⟩ ?_
  refine combine ⟨row028,row028_w,rfl,rfl,row028_ok,row028_inv,row028_small⟩ ?_
  refine combine ⟨row029,row029_w,rfl,rfl,row029_ok,row029_inv,row029_small⟩ ?_
  refine combine ⟨row030,row030_w,rfl,rfl,row030_ok,row030_inv,row030_small⟩ ?_
  refine combine ⟨row031,row031_w,rfl,rfl,row031_ok,row031_inv,row031_small⟩ ?_
  refine combine ⟨row032,row032_w,rfl,rfl,row032_ok,row032_inv,row032_small⟩ ?_
  refine combine ⟨row033,row033_w,rfl,rfl,row033_ok,row033_inv,row033_small⟩ ?_
  refine combine ⟨row034,row034_w,rfl,rfl,row034_ok,row034_inv,row034_small⟩ ?_
  refine combine ⟨row035,row035_w,rfl,rfl,row035_ok,row035_inv,row035_small⟩ ?_
  refine combine ⟨row036,row036_w,rfl,rfl,row036_ok,row036_inv,row036_small⟩ ?_
  refine combine ⟨row037,row037_w,rfl,rfl,row037_ok,row037_inv,row037_small⟩ ?_
  refine combine ⟨row038,row038_w,rfl,rfl,row038_ok,row038_inv,row038_small⟩ ?_
  refine combine ⟨row039,row039_w,rfl,rfl,row039_ok,row039_inv,row039_small⟩ ?_
  refine combine ⟨row040,row040_w,rfl,rfl,row040_ok,row040_inv,row040_small⟩ ?_
  refine combine ⟨row041,row041_w,rfl,rfl,row041_ok,row041_inv,row041_small⟩ ?_
  refine combine ⟨row042,row042_w,rfl,rfl,row042_ok,row042_inv,row042_small⟩ ?_
  refine combine ⟨row043,row043_w,rfl,rfl,row043_ok,row043_inv,row043_small⟩ ?_
  refine combine ⟨row044,row044_w,rfl,rfl,row044_ok,row044_inv,row044_small⟩ ?_
  refine combine ⟨row045,row045_w,rfl,rfl,row045_ok,row045_inv,row045_small⟩ ?_
  refine combine ⟨row046,row046_w,rfl,rfl,row046_ok,row046_inv,row046_small⟩ ?_
  refine combine ⟨row047,row047_w,rfl,rfl,row047_ok,row047_inv,row047_small⟩ ?_
  refine combine ⟨row048,row048_w,rfl,rfl,row048_ok,row048_inv,row048_small⟩ ?_
  refine combine ⟨row049,row049_w,rfl,rfl,row049_ok,row049_inv,row049_small⟩ ?_
  refine combine ⟨row050,row050_w,rfl,rfl,row050_ok,row050_inv,row050_small⟩ ?_
  refine combine ⟨row051,row051_w,rfl,rfl,row051_ok,row051_inv,row051_small⟩ ?_
  refine combine ⟨row052,row052_w,rfl,rfl,row052_ok,row052_inv,row052_small⟩ ?_
  refine combine ⟨row053,row053_w,rfl,rfl,row053_ok,row053_inv,row053_small⟩ ?_
  refine combine ⟨row054,row054_w,rfl,rfl,row054_ok,row054_inv,row054_small⟩ ?_
  refine combine ⟨row055,row055_w,rfl,rfl,row055_ok,row055_inv,row055_small⟩ ?_
  refine combine ⟨row056,row056_w,rfl,rfl,row056_ok,row056_inv,row056_small⟩ ?_
  refine combine ⟨row057,row057_w,rfl,rfl,row057_ok,row057_inv,row057_small⟩ ?_
  refine combine ⟨row058,row058_w,rfl,rfl,row058_ok,row058_inv,row058_small⟩ ?_
  refine combine ⟨row059,row059_w,rfl,rfl,row059_ok,row059_inv,row059_small⟩ ?_
  refine combine ⟨row060,row060_w,rfl,rfl,row060_ok,row060_inv,row060_small⟩ ?_
  refine combine ⟨row061,row061_w,rfl,rfl,row061_ok,row061_inv,row061_small⟩ ?_
  refine combine ⟨row062,row062_w,rfl,rfl,row062_ok,row062_inv,row062_small⟩ ?_
  refine combine ⟨row063,row063_w,rfl,rfl,row063_ok,row063_inv,row063_small⟩ ?_
  refine combine ⟨row064,row064_w,rfl,rfl,row064_ok,row064_inv,row064_small⟩ ?_
  refine combine ⟨row065,row065_w,rfl,rfl,row065_ok,row065_inv,row065_small⟩ ?_
  refine combine ⟨row066,row066_w,rfl,rfl,row066_ok,row066_inv,row066_small⟩ ?_
  refine combine ⟨row067,row067_w,rfl,rfl,row067_ok,row067_inv,row067_small⟩ ?_
  refine combine ⟨row068,row068_w,rfl,rfl,row068_ok,row068_inv,row068_small⟩ ?_
  refine combine ⟨row069,row069_w,rfl,rfl,row069_ok,row069_inv,row069_small⟩ ?_
  refine combine ⟨row070,row070_w,rfl,rfl,row070_ok,row070_inv,row070_small⟩ ?_
  refine combine ⟨row071,row071_w,rfl,rfl,row071_ok,row071_inv,row071_small⟩ ?_
  refine combine ⟨row072,row072_w,rfl,rfl,row072_ok,row072_inv,row072_small⟩ ?_
  refine combine ⟨row073,row073_w,rfl,rfl,row073_ok,row073_inv,row073_small⟩ ?_
  refine combine ⟨row074,row074_w,rfl,rfl,row074_ok,row074_inv,row074_small⟩ ?_
  refine combine ⟨row075,row075_w,rfl,rfl,row075_ok,row075_inv,row075_small⟩ ?_
  refine combine ⟨row076,row076_w,rfl,rfl,row076_ok,row076_inv,row076_small⟩ ?_
  refine combine ⟨row077,row077_w,rfl,rfl,row077_ok,row077_inv,row077_small⟩ ?_
  refine combine ⟨row078,row078_w,rfl,rfl,row078_ok,row078_inv,row078_small⟩ ?_
  refine combine ⟨row079,row079_w,rfl,rfl,row079_ok,row079_inv,row079_small⟩ ?_
  refine combine ⟨row080,row080_w,rfl,rfl,row080_ok,row080_inv,row080_small⟩ ?_
  refine combine ⟨row081,row081_w,rfl,rfl,row081_ok,row081_inv,row081_small⟩ ?_
  refine combine ⟨row082,row082_w,rfl,rfl,row082_ok,row082_inv,row082_small⟩ ?_
  refine combine ⟨row083,row083_w,rfl,rfl,row083_ok,row083_inv,row083_small⟩ ?_
  refine combine ⟨row084,row084_w,rfl,rfl,row084_ok,row084_inv,row084_small⟩ ?_
  refine combine ⟨row085,row085_w,rfl,rfl,row085_ok,row085_inv,row085_small⟩ ?_
  refine combine ⟨row086,row086_w,rfl,rfl,row086_ok,row086_inv,row086_small⟩ ?_
  refine combine ⟨row087,row087_w,rfl,rfl,row087_ok,row087_inv,row087_small⟩ ?_
  refine combine ⟨row088,row088_w,rfl,rfl,row088_ok,row088_inv,row088_small⟩ ?_
  refine combine ⟨row089,row089_w,rfl,rfl,row089_ok,row089_inv,row089_small⟩ ?_
  refine combine ⟨row090,row090_w,rfl,rfl,row090_ok,row090_inv,row090_small⟩ ?_
  refine combine ⟨row091,row091_w,rfl,rfl,row091_ok,row091_inv,row091_small⟩ ?_
  refine combine ⟨row092,row092_w,rfl,rfl,row092_ok,row092_inv,row092_small⟩ ?_
  refine combine ⟨row093,row093_w,rfl,rfl,row093_ok,row093_inv,row093_small⟩ ?_
  refine combine ⟨row094,row094_w,rfl,rfl,row094_ok,row094_inv,row094_small⟩ ?_
  refine combine ⟨row095,row095_w,rfl,rfl,row095_ok,row095_inv,row095_small⟩ ?_
  refine combine ⟨row096,row096_w,rfl,rfl,row096_ok,row096_inv,row096_small⟩ ?_
  refine combine ⟨row097,row097_w,rfl,rfl,row097_ok,row097_inv,row097_small⟩ ?_
  refine combine ⟨row098,row098_w,rfl,rfl,row098_ok,row098_inv,row098_small⟩ ?_
  refine combine ⟨row099,row099_w,rfl,rfl,row099_ok,row099_inv,row099_small⟩ ?_
  refine combine ⟨row100,row100_w,rfl,rfl,row100_ok,row100_inv,row100_small⟩ ?_
  refine combine ⟨row101,row101_w,rfl,rfl,row101_ok,row101_inv,row101_small⟩ ?_
  refine combine ⟨row102,row102_w,rfl,rfl,row102_ok,row102_inv,row102_small⟩ ?_
  refine combine ⟨row103,row103_w,rfl,rfl,row103_ok,row103_inv,row103_small⟩ ?_
  refine combine ⟨row104,row104_w,rfl,rfl,row104_ok,row104_inv,row104_small⟩ ?_
  refine combine ⟨row105,row105_w,rfl,rfl,row105_ok,row105_inv,row105_small⟩ ?_
  refine combine ⟨row106,row106_w,rfl,rfl,row106_ok,row106_inv,row106_small⟩ ?_
  refine combine ⟨row107,row107_w,rfl,rfl,row107_ok,row107_inv,row107_small⟩ ?_
  refine combine ⟨row108,row108_w,rfl,rfl,row108_ok,row108_inv,row108_small⟩ ?_
  refine combine ⟨row109,row109_w,rfl,rfl,row109_ok,row109_inv,row109_small⟩ ?_
  refine combine ⟨row110,row110_w,rfl,rfl,row110_ok,row110_inv,row110_small⟩ ?_
  simp
end Kemeny.Four
end CheckedRowsSource
noncomputable section RosterSource
namespace Kemeny.Roster
open Four Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem projects : labels.map project = ids := by rfl
theorem uniqueTags : (labels.map Prod.fst).Nodup := by decide +kernel
def Occurs (d : Label) := ∃ (r : Row) (w : Witness), (r.tag,w.tails,r.b) = d ∧
  pin r = r ∧ check r = true ∧ checkMatrix r w = true ∧
  (shortMax r && shortMin r) = true
private theorem prepend {a : Label} {t : List Label} (p : Occurs a)
    (q : ∀ d ∈ t, Occurs d) : ∀ d ∈ a::t, Occurs d := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · exact p
  exact q x h
theorem occurs : ∀ d ∈ labels, Occurs d := by
  unfold labels
  refine prepend ⟨row000,row000_w,rfl,rfl,row000_ok,row000_inv,row000_small⟩ ?_
  refine prepend ⟨row001,row001_w,rfl,rfl,row001_ok,row001_inv,row001_small⟩ ?_
  refine prepend ⟨row002,row002_w,rfl,rfl,row002_ok,row002_inv,row002_small⟩ ?_
  refine prepend ⟨row003,row003_w,rfl,rfl,row003_ok,row003_inv,row003_small⟩ ?_
  refine prepend ⟨row004,row004_w,rfl,rfl,row004_ok,row004_inv,row004_small⟩ ?_
  refine prepend ⟨row005,row005_w,rfl,rfl,row005_ok,row005_inv,row005_small⟩ ?_
  refine prepend ⟨row006,row006_w,rfl,rfl,row006_ok,row006_inv,row006_small⟩ ?_
  refine prepend ⟨row007,row007_w,rfl,rfl,row007_ok,row007_inv,row007_small⟩ ?_
  refine prepend ⟨row008,row008_w,rfl,rfl,row008_ok,row008_inv,row008_small⟩ ?_
  refine prepend ⟨row009,row009_w,rfl,rfl,row009_ok,row009_inv,row009_small⟩ ?_
  refine prepend ⟨row010,row010_w,rfl,rfl,row010_ok,row010_inv,row010_small⟩ ?_
  refine prepend ⟨row011,row011_w,rfl,rfl,row011_ok,row011_inv,row011_small⟩ ?_
  refine prepend ⟨row012,row012_w,rfl,rfl,row012_ok,row012_inv,row012_small⟩ ?_
  refine prepend ⟨row013,row013_w,rfl,rfl,row013_ok,row013_inv,row013_small⟩ ?_
  refine prepend ⟨row014,row014_w,rfl,rfl,row014_ok,row014_inv,row014_small⟩ ?_
  refine prepend ⟨row015,row015_w,rfl,rfl,row015_ok,row015_inv,row015_small⟩ ?_
  refine prepend ⟨row016,row016_w,rfl,rfl,row016_ok,row016_inv,row016_small⟩ ?_
  refine prepend ⟨row017,row017_w,rfl,rfl,row017_ok,row017_inv,row017_small⟩ ?_
  refine prepend ⟨row018,row018_w,rfl,rfl,row018_ok,row018_inv,row018_small⟩ ?_
  refine prepend ⟨row019,row019_w,rfl,rfl,row019_ok,row019_inv,row019_small⟩ ?_
  refine prepend ⟨row020,row020_w,rfl,rfl,row020_ok,row020_inv,row020_small⟩ ?_
  refine prepend ⟨row021,row021_w,rfl,rfl,row021_ok,row021_inv,row021_small⟩ ?_
  refine prepend ⟨row022,row022_w,rfl,rfl,row022_ok,row022_inv,row022_small⟩ ?_
  refine prepend ⟨row023,row023_w,rfl,rfl,row023_ok,row023_inv,row023_small⟩ ?_
  refine prepend ⟨row024,row024_w,rfl,rfl,row024_ok,row024_inv,row024_small⟩ ?_
  refine prepend ⟨row025,row025_w,rfl,rfl,row025_ok,row025_inv,row025_small⟩ ?_
  refine prepend ⟨row026,row026_w,rfl,rfl,row026_ok,row026_inv,row026_small⟩ ?_
  refine prepend ⟨row027,row027_w,rfl,rfl,row027_ok,row027_inv,row027_small⟩ ?_
  refine prepend ⟨row028,row028_w,rfl,rfl,row028_ok,row028_inv,row028_small⟩ ?_
  refine prepend ⟨row029,row029_w,rfl,rfl,row029_ok,row029_inv,row029_small⟩ ?_
  refine prepend ⟨row030,row030_w,rfl,rfl,row030_ok,row030_inv,row030_small⟩ ?_
  refine prepend ⟨row031,row031_w,rfl,rfl,row031_ok,row031_inv,row031_small⟩ ?_
  refine prepend ⟨row032,row032_w,rfl,rfl,row032_ok,row032_inv,row032_small⟩ ?_
  refine prepend ⟨row033,row033_w,rfl,rfl,row033_ok,row033_inv,row033_small⟩ ?_
  refine prepend ⟨row034,row034_w,rfl,rfl,row034_ok,row034_inv,row034_small⟩ ?_
  refine prepend ⟨row035,row035_w,rfl,rfl,row035_ok,row035_inv,row035_small⟩ ?_
  refine prepend ⟨row036,row036_w,rfl,rfl,row036_ok,row036_inv,row036_small⟩ ?_
  refine prepend ⟨row037,row037_w,rfl,rfl,row037_ok,row037_inv,row037_small⟩ ?_
  refine prepend ⟨row038,row038_w,rfl,rfl,row038_ok,row038_inv,row038_small⟩ ?_
  refine prepend ⟨row039,row039_w,rfl,rfl,row039_ok,row039_inv,row039_small⟩ ?_
  refine prepend ⟨row040,row040_w,rfl,rfl,row040_ok,row040_inv,row040_small⟩ ?_
  refine prepend ⟨row041,row041_w,rfl,rfl,row041_ok,row041_inv,row041_small⟩ ?_
  refine prepend ⟨row042,row042_w,rfl,rfl,row042_ok,row042_inv,row042_small⟩ ?_
  refine prepend ⟨row043,row043_w,rfl,rfl,row043_ok,row043_inv,row043_small⟩ ?_
  refine prepend ⟨row044,row044_w,rfl,rfl,row044_ok,row044_inv,row044_small⟩ ?_
  refine prepend ⟨row045,row045_w,rfl,rfl,row045_ok,row045_inv,row045_small⟩ ?_
  refine prepend ⟨row046,row046_w,rfl,rfl,row046_ok,row046_inv,row046_small⟩ ?_
  refine prepend ⟨row047,row047_w,rfl,rfl,row047_ok,row047_inv,row047_small⟩ ?_
  refine prepend ⟨row048,row048_w,rfl,rfl,row048_ok,row048_inv,row048_small⟩ ?_
  refine prepend ⟨row049,row049_w,rfl,rfl,row049_ok,row049_inv,row049_small⟩ ?_
  refine prepend ⟨row050,row050_w,rfl,rfl,row050_ok,row050_inv,row050_small⟩ ?_
  refine prepend ⟨row051,row051_w,rfl,rfl,row051_ok,row051_inv,row051_small⟩ ?_
  refine prepend ⟨row052,row052_w,rfl,rfl,row052_ok,row052_inv,row052_small⟩ ?_
  refine prepend ⟨row053,row053_w,rfl,rfl,row053_ok,row053_inv,row053_small⟩ ?_
  refine prepend ⟨row054,row054_w,rfl,rfl,row054_ok,row054_inv,row054_small⟩ ?_
  refine prepend ⟨row055,row055_w,rfl,rfl,row055_ok,row055_inv,row055_small⟩ ?_
  refine prepend ⟨row056,row056_w,rfl,rfl,row056_ok,row056_inv,row056_small⟩ ?_
  refine prepend ⟨row057,row057_w,rfl,rfl,row057_ok,row057_inv,row057_small⟩ ?_
  refine prepend ⟨row058,row058_w,rfl,rfl,row058_ok,row058_inv,row058_small⟩ ?_
  refine prepend ⟨row059,row059_w,rfl,rfl,row059_ok,row059_inv,row059_small⟩ ?_
  refine prepend ⟨row060,row060_w,rfl,rfl,row060_ok,row060_inv,row060_small⟩ ?_
  refine prepend ⟨row061,row061_w,rfl,rfl,row061_ok,row061_inv,row061_small⟩ ?_
  refine prepend ⟨row062,row062_w,rfl,rfl,row062_ok,row062_inv,row062_small⟩ ?_
  refine prepend ⟨row063,row063_w,rfl,rfl,row063_ok,row063_inv,row063_small⟩ ?_
  refine prepend ⟨row064,row064_w,rfl,rfl,row064_ok,row064_inv,row064_small⟩ ?_
  refine prepend ⟨row065,row065_w,rfl,rfl,row065_ok,row065_inv,row065_small⟩ ?_
  refine prepend ⟨row066,row066_w,rfl,rfl,row066_ok,row066_inv,row066_small⟩ ?_
  refine prepend ⟨row067,row067_w,rfl,rfl,row067_ok,row067_inv,row067_small⟩ ?_
  refine prepend ⟨row068,row068_w,rfl,rfl,row068_ok,row068_inv,row068_small⟩ ?_
  refine prepend ⟨row069,row069_w,rfl,rfl,row069_ok,row069_inv,row069_small⟩ ?_
  refine prepend ⟨row070,row070_w,rfl,rfl,row070_ok,row070_inv,row070_small⟩ ?_
  refine prepend ⟨row071,row071_w,rfl,rfl,row071_ok,row071_inv,row071_small⟩ ?_
  refine prepend ⟨row072,row072_w,rfl,rfl,row072_ok,row072_inv,row072_small⟩ ?_
  refine prepend ⟨row073,row073_w,rfl,rfl,row073_ok,row073_inv,row073_small⟩ ?_
  refine prepend ⟨row074,row074_w,rfl,rfl,row074_ok,row074_inv,row074_small⟩ ?_
  refine prepend ⟨row075,row075_w,rfl,rfl,row075_ok,row075_inv,row075_small⟩ ?_
  refine prepend ⟨row076,row076_w,rfl,rfl,row076_ok,row076_inv,row076_small⟩ ?_
  refine prepend ⟨row077,row077_w,rfl,rfl,row077_ok,row077_inv,row077_small⟩ ?_
  refine prepend ⟨row078,row078_w,rfl,rfl,row078_ok,row078_inv,row078_small⟩ ?_
  refine prepend ⟨row079,row079_w,rfl,rfl,row079_ok,row079_inv,row079_small⟩ ?_
  refine prepend ⟨row080,row080_w,rfl,rfl,row080_ok,row080_inv,row080_small⟩ ?_
  refine prepend ⟨row081,row081_w,rfl,rfl,row081_ok,row081_inv,row081_small⟩ ?_
  refine prepend ⟨row082,row082_w,rfl,rfl,row082_ok,row082_inv,row082_small⟩ ?_
  refine prepend ⟨row083,row083_w,rfl,rfl,row083_ok,row083_inv,row083_small⟩ ?_
  refine prepend ⟨row084,row084_w,rfl,rfl,row084_ok,row084_inv,row084_small⟩ ?_
  refine prepend ⟨row085,row085_w,rfl,rfl,row085_ok,row085_inv,row085_small⟩ ?_
  refine prepend ⟨row086,row086_w,rfl,rfl,row086_ok,row086_inv,row086_small⟩ ?_
  refine prepend ⟨row087,row087_w,rfl,rfl,row087_ok,row087_inv,row087_small⟩ ?_
  refine prepend ⟨row088,row088_w,rfl,rfl,row088_ok,row088_inv,row088_small⟩ ?_
  refine prepend ⟨row089,row089_w,rfl,rfl,row089_ok,row089_inv,row089_small⟩ ?_
  refine prepend ⟨row090,row090_w,rfl,rfl,row090_ok,row090_inv,row090_small⟩ ?_
  refine prepend ⟨row091,row091_w,rfl,rfl,row091_ok,row091_inv,row091_small⟩ ?_
  refine prepend ⟨row092,row092_w,rfl,rfl,row092_ok,row092_inv,row092_small⟩ ?_
  refine prepend ⟨row093,row093_w,rfl,rfl,row093_ok,row093_inv,row093_small⟩ ?_
  refine prepend ⟨row094,row094_w,rfl,rfl,row094_ok,row094_inv,row094_small⟩ ?_
  refine prepend ⟨row095,row095_w,rfl,rfl,row095_ok,row095_inv,row095_small⟩ ?_
  refine prepend ⟨row096,row096_w,rfl,rfl,row096_ok,row096_inv,row096_small⟩ ?_
  refine prepend ⟨row097,row097_w,rfl,rfl,row097_ok,row097_inv,row097_small⟩ ?_
  refine prepend ⟨row098,row098_w,rfl,rfl,row098_ok,row098_inv,row098_small⟩ ?_
  refine prepend ⟨row099,row099_w,rfl,rfl,row099_ok,row099_inv,row099_small⟩ ?_
  refine prepend ⟨row100,row100_w,rfl,rfl,row100_ok,row100_inv,row100_small⟩ ?_
  refine prepend ⟨row101,row101_w,rfl,rfl,row101_ok,row101_inv,row101_small⟩ ?_
  refine prepend ⟨row102,row102_w,rfl,rfl,row102_ok,row102_inv,row102_small⟩ ?_
  refine prepend ⟨row103,row103_w,rfl,rfl,row103_ok,row103_inv,row103_small⟩ ?_
  refine prepend ⟨row104,row104_w,rfl,rfl,row104_ok,row104_inv,row104_small⟩ ?_
  refine prepend ⟨row105,row105_w,rfl,rfl,row105_ok,row105_inv,row105_small⟩ ?_
  refine prepend ⟨row106,row106_w,rfl,rfl,row106_ok,row106_inv,row106_small⟩ ?_
  refine prepend ⟨row107,row107_w,rfl,rfl,row107_ok,row107_inv,row107_small⟩ ?_
  refine prepend ⟨row108,row108_w,rfl,rfl,row108_ok,row108_inv,row108_small⟩ ?_
  refine prepend ⟨row109,row109_w,rfl,rfl,row109_ok,row109_inv,row109_small⟩ ?_
  refine prepend ⟨row110,row110_w,rfl,rfl,row110_ok,row110_inv,row110_small⟩ ?_
  simp
theorem select (d : Label) (hd : d ∈ labels) :
    ∃ r w, Included r w ∧ (r.tag,w.tails,r.b) = d := by
  obtain ⟨r,w,rfl,e,h,hw,t⟩ := occurs _ hd
  exact ⟨r,w,⟨hd,e,h,hw,Bool.and_eq_true _ _ |>.mp t⟩,rfl⟩
theorem same {r s : Row} {u v : Witness} (hu : Included r u) (hv : Included s v)
    (e : r.tag = s.tag) : u.tails = v.tails ∧ r.b = s.b := by
  have eq := List.inj_on_of_nodup_map uniqueTags hu.1 hv.1 e
  exact Prod.mk.inj (Prod.mk.inj eq).2
end Kemeny.Roster
end RosterSource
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
noncomputable section BridgeWitnessSource
namespace Kemeny.CoreCode
open Strand Doubling DartGraph
variable {r : ℕ}
/-- Two vertices, r loops and a single bridge. -/
def dumb (r : ℕ) : DartGraph (Dart (Option (Fin r))) Bool :=
  pairedCore (fun d => match d.1 with
    | none => d.2
    | some i => decide (i.val ≠ 0))
theorem dumb_degree (hr : 2 ≤ r) (v : Bool) : 3 ≤ (dumb r).degree v := by
  let i : Fin r := ⟨v.toNat,by cases v <;> simp <;> omega⟩
  let s : Finset (Dart (Option (Fin r))) := {(none,v),(some i,false),(some i,true)}
  have c : s.card = 3 := by simp [s]
  rw [← c]
  apply Finset.card_le_card
  intro d h
  simp only [s,Finset.mem_insert,Finset.mem_singleton] at h
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rcases h with rfl|rfl|rfl <;> cases v <;> rfl
theorem dumb_conn (r : ℕ) : (dumb r).Connected := by
  intro i j
  generalize (dumb r).tail i = x
  generalize (dumb r).tail j = y
  cases x <;> cases y
  · exact .refl
  · exact .single ⟨(none,false),rfl,rfl⟩
  · exact .single ⟨(none,true),rfl,rfl⟩
  · exact .refl
theorem dumb_bridge (r : ℕ) : Bridge (dumb r) none := by
  refine ⟨{false},rfl,Bool.false_ne_true.symm,?_⟩
  rintro ⟨i,b⟩ h
  cases i
  · exact (h rfl).elim
  · exact Iff.rfl
theorem bridge_map {I J V W : Type} {C : DartGraph (Dart I) V}
    {B : DartGraph (Dart J) W} (σ : I ≃ J) (φ : Iso C B)
    (h : ∀ d, φ.toDart d = (σ d.1,d.2)) {i : I} (hi : Bridge C i) :
    Bridge B (σ i) := by
  obtain ⟨s,x,y,z⟩ := hi
  let t : Set W := {v | ∃ d, C.tail d ∈ s ∧ B.tail (φ.toDart d) = v}
  have e (d) : B.tail (φ.toDart d) ∈ t ↔ C.tail d ∈ s := by
    constructor
    · rintro ⟨a,ha,he⟩
      rwa [← (φ.tails _ _).mpr he]
    · intro hd
      exact ⟨d,hd,rfl⟩
  have u := e (i,false)
  have v := e (i,true)
  rw [h] at u v
  refine ⟨t,u.mpr x,fun k => y (v.mp k),?_⟩
  intro j hj
  obtain ⟨d,rfl⟩ := φ.toDart.surjective j
  rw [← φ.rev,e,e]
  apply z d
  rw [h] at hj
  exact fun a => hj (congrArg σ a)
theorem witness (hr : 2 ≤ r) : ∃ c : Code r, ∃ e : Ed c, Bridge (gr c) e := by
  have he : vertices (dumb r) = Finset.univ := by
    ext v
    exact Finset.mem_filter.trans (and_iff_left (dumb_degree hr v))
  have hv : (vertices (dumb r)).card + r = Fintype.card (Option (Fin r)) + 1 := by
    rw [he,Finset.card_univ,Fintype.card_bool,Fintype.card_option,Fintype.card_fin]
    omega
  obtain ⟨c,σ,φ,h⟩ := encode (dumb r) (fun _ => rfl) (fun _ => dumb_degree hr _)
    (dumb_conn r) (by simp) (by simp; omega) hv
  exact ⟨c,σ none,bridge_map σ φ h (dumb_bridge r)⟩
end Kemeny.CoreCode
end BridgeWitnessSource
noncomputable section CatalogSource
/- The finite rank catalogue describes exactly all graph scores. -/
namespace Kemeny.Catalog
open Strand CoreCode GraphK Doubling Offsets Subdivide Profile FirstHit
variable {r m : ℕ} (c : Code r)
theorem mindeg : (gr c).MinThree := c.prop.2.1
theorem conn : (gr c).Connected := c.prop.2.2.1
def fund := (gr c).fundamental (mindeg c) (conn c)
def mat := H (fund c)
def rat := (H_rational (gr c) (mindeg c) (conn c)).choose
def score (l : Ed c → ℤ) := form (rat c) (liftInt l)
theorem mat_rat (i j : Ed c) : mat c i j = (rat c i j : ℝ) :=
  (H_rational (gr c) (mindeg c) (conn c)).choose_spec i j
theorem symm (i j : Ed c) : rat c i j = rat c j i := by
  have he : mat c i j = mat c j i := symmetric _ _ _
  rw [mat_rat, mat_rat] at he
  exact_mod_cast he
theorem score_eq (l : Ed c → ℤ) : (score c l : ℝ) = form (mat c) (liftInt l) := by
  simp [score,form,dot,action,liftInt,mat_rat]
theorem curvature (u : Ed c → ℝ) (hu : ∑ i, u i = 0) :
    ∑ i, u i ^ 2 ≤ 3 * (-form (mat c) u) := by
  have hP := ((gr c).isFundamental (mindeg c) (conn c)
      (fun _ => 1) (fun _ => Nat.one_pos)).poisson
  exact (compatible (gr c) (mindeg c) (rev c)).curvature hP u hu
theorem diagonal (i : Ed c) : 2 ≤ rat c i i ∧ (rat c i i = 2 ↔ Bridge (gr c) i) := by
  have he : 2 ≤ mat c i i := diag_ge_two (gr c) (mindeg c) (conn c) i
  have hi : mat c i i = 2 ↔ Bridge (gr c) i := diag_eq_two_iff (gr c) (mindeg c) (conn c) (rev c) i
  rw [mat_rat] at he hi
  exact ⟨by exact_mod_cast he,by exact_mod_cast hi⟩
variable {D V : Type} [Fintype D] [DecidableEq D] [DecidableEq V] {G : DartGraph D V}
def num (G : DartGraph D V) (m : ℕ) (s : D) : ℝ := 2 * m * (value G s + 1/2)
theorem compute (hd : MinTwo G) (hc : G.Connected)
    (ψ : Iso (gr c) (core hd)) (h : admissible (bound c) m (lengths ψ)) (s : D) :
    num G m s = score c (lengths ψ) := by
  let E := unitExpansion (gr c) (mindeg c)
  have hp : E.Poisson (fund c) :=
    ((gr c).isFundamental (mindeg c) (conn c) _ (fun _ => Nat.one_pos)).poisson
  obtain ⟨f,hf⟩ := realizes (stretch E (positive c) h) ψ
    (dart_length ψ (rev c)) (fun _ _ => rfl) hc (Classical.arbitrary _)
  obtain ⟨i,rfl⟩ := f.surjective s
  rw [num,hf,score_eq]
  exact stretch_value (positive c) hp h i
set_option synthInstance.maxSize 512 in
theorem expand (l : Ed c → ℤ) (h : admissible (bound c) m l) :
    ∃ (D V : Type) (_f : Fintype D) (_v : Fintype V) (_d : DecidableEq D) (_w : DecidableEq V)
      (G : DartGraph D V) (hd : MinTwo G) (ψ : Iso (gr c) (core hd)),
      G.Connected ∧ Simple G ∧ Fintype.card D = 2*m ∧ m+1 = Fintype.card V + r ∧
      lengths ψ = l ∧ (∀ i, num G m i = score c l) := by
  let hw := dep_symm (rev c) l
  let T := graph hw
  let : Fintype (Set.range (label hw)) :=
    Fintype.ofSurjective T.tail (by rintro ⟨_,s,rfl⟩; exact ⟨s,rfl⟩)
  let hd := min_two hw (mindeg c)
  let ψ := recoverIso hw (mindeg c)
  have hc : T.Connected := connected hw (conn c)
  have hs : Simple T := (roundtrip hw (mindeg c) (conn c) (Classical.arbitrary _)).mpr
    (legal_of_lower c.val.2 l h.2)
  have eh (i : Ed c) : 0 < l i := (positive c i).trans_le (h.2 i)
  have el : lengths ψ = l := by
    funext i
    have a : depth hd (ψ.toDart (i,false)) = (l i).toNat - 1 :=
      (recover hw (mindeg c) (i,false)).2
    rw [lengths,a]
    have := eh i
    omega
  have em : Fintype.card (Site (dep l)) = 2*m := by
    rw [total,Fintype.sum_prod_type]
    have en : ∑ i, (l i).toNat = m := by
      have ht : ((∑ i, (l i).toNat : ℕ) : ℤ) = m := by
        rw [Nat.cast_sum,← h.1]
        exact Finset.sum_congr rfl (fun i _ => Int.toNat_of_nonneg (eh i).le)
      exact_mod_cast ht
    have ex (i : Ed c) : (l i).toNat - 1 + 1 = (l i).toNat := by have := eh i; omega
    simp [dep,ex,Finset.sum_add_distrib,en,two_mul]
  have hn := expanded_count hw (mindeg c)
  have ec : Fintype.card (Dart (Ed c)) = 2*c.val.1.val := by
    simp [Dart,Ed,Nat.mul_comm]
  rw [ec,em] at hn
  refine ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,T,hd,ψ,hc,hs,em,?_,el,?_⟩
  · have hq : (vertices (gr c)).card + r = c.val.1.val+1 := c.prop.2.2.2
    omega
  · intro i
    exact (compute c hd hc ψ (by rwa [el]) i).trans (congrArg (fun x => (score c x : ℝ)) el)
end Kemeny.Catalog
end CatalogSource
noncomputable section RowGraphSource
namespace Kemeny.RowGraph
open Bounds Four CoreCode RowBounds Strand GraphK Doubling Offsets Profile FirstHit Subdivide
variable {r : Row} {w : Witness} {m : ℕ}
variable {D V : Type} [Fintype D] [DecidableEq D] [DecidableEq V] {G : DartGraph D V}
  {hd : MinTwo G} (hw : checkMatrix r w = true)
def value (r : Row) (w : Witness) (l : E r → ℤ) : ℝ := form (table r w) (liftInt l)
include hw
theorem nonempty : Nonempty (E r) := by
  obtain ⟨_,a,b⟩ := sizes hw
  exact ⟨⟨0,by omega⟩⟩
omit [DecidableEq D] in
theorem normalize (ψ : Iso (model r w) (core hd)) (hs : Simple G)
    (hc : G.Connected) (hm : Fintype.card D = 2*m) :
    ∃ φ : Iso (model r w) (core hd), admissible (B r) m (lengths φ) := by
  have h := (legal (tail r w) (lengths ψ) (length_pos ψ)).mp
    (original_legal ψ (fun _ => rfl) hs)
  obtain ⟨σ,u,v⟩ := Orbit.normalize _ _ (first r w) first_spec _ h
  obtain ⟨ρ,k⟩ := permutes (tail r w) σ u
  let φ : Iso (model r w) (core hd) := join ρ ψ
  have e (i : E r) : (lengths φ i).toNat = (lengths ψ (σ i)).toNat := by
    have t := dart_length ψ (fun _ => rfl) (ρ.toDart (i,false))
    rw [k] at t
    exact (dart_length φ (fun _ => rfl) (i,false)).trans t.symm
  let _ := nonempty hw
  refine ⟨φ,length_sum φ (fun _ => rfl) hc (Classical.arbitrary _) hm,
    (RowBounds.lower hw _).mpr ⟨?_,length_pos φ⟩⟩
  exact (show (fun i => (lengths φ i).toNat) =
    (fun i => (lengths ψ i).toNat) ∘ σ from funext e).symm ▸ v
theorem compute (hc : G.Connected) (φ : Iso (model r w) (core hd))
    (h : admissible (B r) m (lengths φ)) (s : D) :
    Catalog.num G m s = value r w (lengths φ) := by
  let _ := nonempty hw
  let X := unitExpansion (model r w) (min_three hw)
  have hp : X.Poisson (inverse r w) := by
    rw [← Four.fundamental hw (Four.connected hw)]
    exact ((model r w).isFundamental (min_three hw) (Four.connected hw) _ (fun _ => Nat.one_pos)).poisson
  obtain ⟨f,hf⟩ := realizes (stretch X (pos hw) h) φ
    (dart_length φ (fun _ => rfl)) (fun _ _ => rfl) hc (Classical.arbitrary _)
  obtain ⟨i,rfl⟩ := f.surjective s
  rw [Catalog.num,hf]
  exact stretch_value (pos hw) hp h i
set_option synthInstance.maxSize 512 in
theorem expand {c : Code 4} (ρ : Iso (model r w) (gr c))
    (l : E r → ℤ) (h : admissible (B r) m l) :
    ∃ (D V : Type) (_f : Fintype D) (_v : Fintype V) (_d : DecidableEq D) (_u : DecidableEq V)
      (G : DartGraph D V) (hd : MinTwo G) (ψ : Iso (model r w) (core hd)),
      G.Connected ∧ Simple G ∧ Fintype.card D = 2*m ∧ m+1 = Fintype.card V + 4 ∧
      lengths ψ = l ∧ (∀ i, Catalog.num G m i = value r w l) := by
  let _ := nonempty hw
  let hh := dep_symm (C:=model r w) (fun _ => rfl) l
  let T := graph hh
  let : Fintype (Set.range (Subdivide.label hh)) :=
    Fintype.ofSurjective T.tail (by rintro ⟨_,s,rfl⟩; exact ⟨s,rfl⟩)
  let hd := min_two hh (min_three hw)
  let ψ := recoverIso hh (min_three hw)
  have hc : T.Connected := Subdivide.connected hh (Four.connected hw)
  obtain ⟨hn,eh⟩ := (RowBounds.lower hw l).mp h.2
  have hs : Simple T := (roundtrip hh (min_three hw) (Four.connected hw) (Classical.arbitrary _)).mpr
    ((legal (tail r w) l eh).mpr (Orbit.normalized_legal _ _ _ _ hn))
  have el : lengths ψ = l := by
    funext i
    have a : depth hd (ψ.toDart (i,false)) = (l i).toNat - 1 :=
      (recover hh (min_three hw) (i,false)).2
    rw [lengths,a]
    have := eh i
    omega
  have em : Fintype.card (Site (dep l)) = 2*m := by
    rw [total,Fintype.sum_prod_type]
    have en : ∑ i, (l i).toNat = m := by
      have ht : ((∑ i, (l i).toNat : ℕ) : ℤ) = m := by
        rw [Nat.cast_sum,← h.1]
        exact Finset.sum_congr rfl (fun i _ => Int.toNat_of_nonneg (eh i).le)
      exact_mod_cast ht
    have ex (i : E r) : (l i).toNat - 1 + 1 = (l i).toNat := by have := eh i; omega
    simp [dep,ex,Finset.sum_add_distrib,en,two_mul]
  let δ := join (invert ρ) ψ
  have hv := δ.count
  rw [vertex_core] at hv
  have ec : Fintype.card (Dart (Ed c)) = 2*c.val.1.val := by simp [Dart,Ed,Nat.mul_comm]
  have rank := card_balance hd
  rw [← hv,← Fintype.card_congr δ.toDart,ec,em] at rank
  refine ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,T,hd,ψ,hc,hs,em,?_,el,?_⟩
  · have hq : (vertices (gr c)).card + 4 = c.val.1.val+1 := c.prop.2.2.2
    omega
  · intro i
    exact (compute hw hc ψ (by rwa [el]) i).trans (congrArg (value r w) el)
end Kemeny.RowGraph
end RowGraphSource
noncomputable section ShortMaxSource
namespace Kemeny.Short
open Four Bounds Roster RowList RowBounds RowGraph Offsets
variable {r s : Row} {u v : Witness} {m num den tag : ℕ} {xs : List (List ℕ)}
  {l : E r → ℤ} {k : E s → ℤ}
theorem lookup (h : Included r u) {t b : List ℕ} (mem : (r.tag,t,b) ∈ labels) :
    u.tails = t ∧ r.b = b :=
  Prod.mk.inj (Prod.mk.inj (List.inj_on_of_nodup_map uniqueTags h.1 mem rfl)).2
theorem max_bound (e : (m,num,den,tag,xs) ∈ maxima) (h : Included r u)
    (hl : admissible (B r) m l) :
    (den : ℝ)*value r u l ≤ num ∧
    ((den : ℝ)*value r u l = num ↔ tag = r.tag ∧ pack r l ∈ xs) := by
  obtain ⟨_,_,hc,hw,hu,_⟩ := h
  obtain ⟨hy,hx⟩ := feasible hw hl
  obtain ⟨a,b⟩ := short_max hc hw (Four.connected hw) hu e hy hx
  have hd : (0:ℝ) < r.denom := by exact_mod_cast (shape hc).1
  have t : (r.denom:ℝ)*((den:ℝ)*value r u l) = (↑(den * quad r (pack r l)) : ℝ) := by
    rw [mul_left_comm,value,scaled hc hw hl,Nat.cast_mul]
  rw [← mul_le_mul_iff_right₀ hd,← mul_right_inj' hd.ne',t,mul_comm (r.denom:ℝ) num,
    ← Nat.cast_mul]
  exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩
theorem max_attained (e : (m,num,den,tag,xs) ∈ maxima) :
    ∃ r u l, Included r u ∧ admissible (B r) m l ∧
      (den : ℝ)*value r u l = num := by
  obtain ⟨_,hn,t,b,ht,hx,_⟩ := max_info e
  obtain ⟨r,u,h,hq⟩ := select _ ht
  obtain ⟨he,_,hb⟩ := Prod.mk.inj hq |>.imp_right Prod.mk.inj
  obtain ⟨x,hy⟩ := xs.exists_mem_of_ne_nil hn
  have ha := hx _ hy
  rw [← hb] at ha
  have hl := (legal_iff _ ha.1.1).mpr ha
  refine ⟨r,u,_,h,hl,(max_bound e h hl).2.mpr ⟨he.symm,?_⟩⟩
  rwa [RowList.recover ha.1.1]
theorem max_class (e : (m,num,den,tag,xs) ∈ maxima) (h : Included r u) (g : Included s v)
    (hl : admissible (B r) m l) (hk : admissible (B s) m k)
    (a : (den:ℝ)*value r u l = num) (b : (den:ℝ)*value s v k = num) :
    RowIso.Same r u s v l k := by
  obtain ⟨he,hx⟩ := (max_bound e h hl).2.mp a
  obtain ⟨hf,hy⟩ := (max_bound e g hk).2.mp b
  obtain ⟨_,_,t,z,ht,_,ho⟩ := max_info e
  rw [he] at ht
  rw [← (lookup h ht).1] at ho
  have hu := h.2.2.2.1
  have hv := g.2.2.2.1
  have hi := orbital hu hv (same h g (he.symm.trans hf)).1 ho hx hy
  rwa [pack_inv hu hl,pack_inv hv hk] at hi
end Kemeny.Short
end ShortMaxSource
noncomputable section EnvelopeSource
/-!
# Comparing finitely many kernel optima
The candidate type can depend on the kernel. A common residue class is
parametrized by a step k and mass m k. All scores use the same normalization.
-/
namespace Kemeny.Envelope
structure Coeff (R : Type*) where
  c : R
  t : R
  δ : R
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
variable {I : Type*}
def value (a : Coeff R) (m : ℕ) : R := a.c * m ^ 2 - a.t * m - a.δ
/-- Prefer a larger quadratic coefficient, then smaller linear and constant
losses. Equality of all coefficients permits a tie. -/
def Prefers (a b : Coeff R) : Prop :=
  b.c ≤ a.c ∧ (b.c = a.c → a.t ≤ b.t) ∧ (b.c = a.c → b.t = a.t → a.δ ≤ b.δ)
def Winner (A : I → Coeff R) (i : I) : Prop := ∀ j, Prefers (A i) (A j)
omit [Archimedean R] [IsStrictOrderedRing R] [Field R] in
theorem Prefers.antisymm {a b : Coeff R} (ha : Prefers a b) (hb : Prefers b a) : a = b := by
  have hc := le_antisymm hb.1 ha.1
  have ht := le_antisymm (ha.2.1 hc.symm) (hb.2.1 hc)
  have hd := le_antisymm (ha.2.2 hc.symm ht.symm) (hb.2.2 hc ht)
  cases a; cases b
  simp_all
variable [Fintype I] [Nonempty I]
omit [Archimedean R] [IsStrictOrderedRing R] [Field R] in
theorem exists_winner (A : I → Coeff R) : ∃ i, Winner A i := by
  classical
  obtain ⟨u, _, hu⟩ := Finset.univ.exists_max_image (fun i => (A i).c) Finset.univ_nonempty
  let C := Finset.univ.filter fun i => (A i).c = (A u).c
  have hC : u ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  obtain ⟨v, hv, ht⟩ := C.exists_min_image (fun i => (A i).t) ⟨u, hC⟩
  let T := C.filter fun i => (A i).t = (A v).t
  have hT : v ∈ T := Finset.mem_filter.mpr ⟨hv, rfl⟩
  obtain ⟨w, hw, hd⟩ := T.exists_min_image (fun i => (A i).δ) ⟨v, hT⟩
  obtain ⟨hwC, hwt⟩ := Finset.mem_filter.mp hw
  have hwc := (Finset.mem_filter.mp hwC).2
  have memC (j) (hj : (A j).c = (A w).c) : j ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.trans hwc⟩
  exact ⟨w, fun j => ⟨(hu j (Finset.mem_univ _)).trans_eq hwc.symm,
    fun hj => hwt.le.trans (ht j (memC j hj)),
    fun hj he => hd j (Finset.mem_filter.mpr ⟨memC j hj, he.trans hwt⟩)⟩⟩
theorem Prefers.eventual {a b : Coeff R} (h : Prefers a b) :
    ∃ M : ℕ, ∀ m ≥ M, value b m ≤ value a m ∧ (value b m = value a m → a = b) := by
  rcases h.1.eq_or_lt with hc | hc
  · rcases (h.2.1 hc).eq_or_lt with ht | ht
    · have hd := h.2.2 hc ht.symm
      refine ⟨0, fun m _ => ?_⟩
      unfold value
      rw [hc, ht]
      refine ⟨sub_le_sub_left hd _, ?_⟩
      intro he
      exact h.antisymm ⟨hc.ge, fun _ => ht.ge, fun _ _ => by linarith only [he]⟩
    · obtain ⟨M, hM⟩ := exists_nat_gt ((a.δ - b.δ) / (b.t - a.t))
      refine ⟨M, fun m hm => ?_⟩
      have hh := (div_lt_iff₀ (sub_pos.mpr ht)).mp
        (hM.trans_le (Nat.cast_le.mpr hm))
      have hlt : value b m < value a m := by
        unfold value
        rw [hc]
        linarith only [hh]
      exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩
  · obtain ⟨M, hM⟩ := exists_nat_gt ((a.t - b.t + |a.δ - b.δ|) / (a.c - b.c))
    refine ⟨max 1 M, fun m hm => ?_⟩
    have hm1 : (1 : R) ≤ m := by exact_mod_cast (le_max_left 1 M).trans hm
    have hh := (div_lt_iff₀ (sub_pos.mpr hc)).mp
      (hM.trans_le (Nat.cast_le.mpr ((le_max_right 1 M).trans hm)))
    have hlt : value b m < value a m := by
      unfold value
      linarith only [mul_lt_mul_of_pos_left hh (zero_lt_one.trans_le hm1),
        mul_le_mul_of_nonneg_right hm1 (abs_nonneg (a.δ - b.δ)), le_abs_self (a.δ - b.δ)]
    exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩
omit [Nonempty I] in
private theorem uniform (P : I → ℕ → Prop) (h : ∀ i, ∃ n, ∀ k ≥ n, P i k) :
    ∃ n, ∀ k ≥ n, ∀ i, P i k := by
  let f := fun i => (h i).choose
  exact ⟨Finset.univ.sup f, fun k hk i =>
    (h i).choose_spec k ((Finset.le_sup (f := f) (Finset.mem_univ i)).trans hk)⟩
/-- All ties at the maximum are permanent once the common mass is large. -/
theorem eventual_winners (A : I → Coeff R) :
    ∃ w M, Winner A w ∧ ∀ m ≥ M, ∀ i,
      value (A i) m ≤ value (A w) m ∧
      (value (A i) m = value (A w) m ↔ Winner A i) := by
  obtain ⟨w, hw⟩ := exists_winner A
  obtain ⟨M, hM⟩ := uniform
    (fun i m => value (A i) m ≤ value (A w) m ∧
      (value (A i) m = value (A w) m → A w = A i))
    (fun i => (hw i).eventual)
  refine ⟨w, M, hw, ?_⟩
  intro m hm i
  obtain ⟨hle, heq⟩ := hM m hm i
  refine ⟨hle, ?_, ?_⟩
  · intro he j
    rw [← heq he]
    exact hw j
  · intro hi
    rw [(hi w).antisymm (hw i)]
variable {X : I → Type*}
/-- The local description includes attainment and every tie. A candidate
can encode a kernel-specific vector of edge lengths. -/
def Local (A : I → Coeff R) (mass : ℕ → ℕ)
    (F : ∀ i, ℕ → X i → Prop) (score : ∀ i, ℕ → X i → R)
    (opt : ∀ i, ℕ → X i → Prop) (i : I) (k : ℕ) : Prop :=
  (∃ x, opt i k x) ∧
  (∀ x, F i k x → score i k x ≤ value (A i) (mass k)) ∧
  ∀ x, opt i k x ↔ F i k x ∧ score i k x = value (A i) (mass k)
def Global (F : ∀ i, ℕ → X i → Prop) (score : ∀ i, ℕ → X i → R)
    (k : ℕ) (i : I) (x : X i) : Prop :=
  F i k x ∧ ∀ j (y : X j), F j k y → score j k y ≤ score i k x
/-- Finite-kernel envelope along a common progression. The kernel set is
fixed and nonempty. The global solutions are exactly the local solutions
of the winning kernels, with no restriction on multiplicities. -/
theorem merge (A : I → Coeff R) (mass : ℕ → ℕ) (hm : ∀ k, k ≤ mass k)
    (F : ∀ i, ℕ → X i → Prop) (score : ∀ i, ℕ → X i → R)
    (opt : ∀ i, ℕ → X i → Prop)
    (hloc : ∀ i, ∃ N, ∀ k ≥ N, Local A mass F score opt i k) :
    ∃ (W : Finset I) (w : I) (N : ℕ), w ∈ W ∧ (∀ i, i ∈ W ↔ Winner A i) ∧
      ∀ k ≥ N,
        (∀ i, i ∈ W ↔ ∃ x, Global F score k i x) ∧
        (∀ i x, Global F score k i x ↔ i ∈ W ∧ opt i k x) ∧
        (∀ i x, F i k x → score i k x ≤ value (A w) (mass k)) ∧
        ∀ i x, Global F score k i x → score i k x = value (A w) (mass k) := by
  classical
  obtain ⟨w, M, hw, hcomp⟩ := eventual_winners A
  obtain ⟨L, hL⟩ := uniform (Local A mass F score opt) hloc
  let W := Finset.univ.filter (Winner A)
  have mem (i) : i ∈ W ↔ Winner A i := by simp [W]
  refine ⟨W, w, max M L, (mem w).mpr hw, mem, ?_⟩
  intro k hk
  have hc := hcomp (mass k) (((le_max_left _ _).trans hk).trans (hm k))
  have hl := hL k ((le_max_right _ _).trans hk)
  have bound (i) (x : X i) (hx : F i k x) :
      score i k x ≤ value (A w) (mass k) :=
    ((hl i).2.1 x hx).trans (hc i).1
  obtain ⟨a, ha⟩ := (hl w).1
  obtain ⟨hfa, hsa⟩ := ((hl w).2.2 a).mp ha
  have attained (i) (x : X i) (hx : Global F score k i x) :
      score i k x = value (A w) (mass k) :=
    le_antisymm (bound i x hx.1) (hsa.ge.trans (hx.2 w a hfa))
  have exact_opt (i) (x : X i) : Global F score k i x ↔ i ∈ W ∧ opt i k x := by
    rw [mem, (hl i).2.2]
    constructor
    · intro hx
      have he := attained i x hx
      have hi := le_antisymm (hc i).1 (he.ge.trans ((hl i).2.1 x hx.1))
      exact ⟨(hc i).2.mp hi, hx.1, he.trans hi.symm⟩
    · rintro ⟨hi, hx, he⟩
      exact ⟨hx, fun j y hy => (bound j y hy).trans_eq (he.trans ((hc i).2.mpr hi)).symm⟩
  refine ⟨?_, exact_opt, bound, attained⟩
  intro i
  constructor
  · intro hi
    obtain ⟨x, hx⟩ := (hl i).1
    exact ⟨x, (exact_opt i x).mpr ⟨hi, hx⟩⟩
  · rintro ⟨x, hx⟩
    exact ((exact_opt i x).mp hx).1
open Offsets
variable {J : I → Type*} [∀ i, Fintype (J i)]
def coefficients (H : ∀ i, J i → J i → R) (p : ∀ i, J i → R)
    (b : ∀ i, J i → ℤ) (δ : I → R) (i : I) : Coeff R :=
  ⟨form (H i) (p i), dot (gap (H i) (p i)) (liftInt (b i)), δ i⟩
def feasible (b : ∀ i, J i → ℤ) (r L : ℕ) (i : I) (k : ℕ) (l : J i → ℤ) :=
  admissible (b i) (r + k * L) l
def quadratic (H : ∀ i, J i → J i → R) (i : I) (_ : ℕ) (l : J i → ℤ) : R :=
  form (H i) (liftInt l)
def affine (S : ∀ i, Finset (J i → ℤ)) (q : ∀ i, J i → ℤ) (i : I) (k : ℕ) (l : J i → ℤ) :=
  ∃ x ∈ S i, l = fun j => x j + k * q i j
/-- Direct application to a family of fixed-kernel quadratic forms.
The edge types may differ. L is any common positive denominator. -/
theorem merge_quadratics (H : ∀ i, J i → J i → R) (b : ∀ i, J i → ℤ) (r L : ℕ)
    (p : ∀ i, J i → R) (q : ∀ i, J i → ℤ)
    (hs : ∀ i j k, H i j k = H i k j)
    (hc : ∀ i (y : J i → R), ∑ j, y j = 0 → ∑ j, y j ^ 2 ≤ 3 * (-form (H i) y))
    (hp : ∀ i, simplex (p i))
    (hmax : ∀ i x, simplex x → form (H i) x ≤ form (H i) (p i))
    (hL : 0 < L) (hq : ∀ i j, (q i j : R) = L * p i j) :
    ∃ (δ : I → R) (S : ∀ i, Finset (J i → ℤ)) (W : Finset I) (w : I) (N : ℕ),
      (∀ i, (S i).Nonempty) ∧ w ∈ W ∧
      (∀ i, i ∈ W ↔ Winner (coefficients H p b δ) i) ∧ ∀ k ≥ N,
        (∀ i, i ∈ W ↔ ∃ x, Global (feasible b r L) (quadratic H) k i x) ∧
        (∀ i x, Global (feasible b r L) (quadratic H) k i x ↔ i ∈ W ∧ affine S q i k x) ∧
        (∀ i x, feasible b r L i k x →
          quadratic H i k x ≤ value (coefficients H p b δ w) (r + k * L)) ∧
        ∀ i x, Global (feasible b r L) (quadratic H) k i x →
          quadratic H i k x = value (coefficients H p b δ w) (r + k * L) := by
  let mass := fun k => r + k * L
  have he (i) := eventual_quadratic (H i) (b i) r L (p i) (q i)
    (hs i) (hc i) (hp i) (hmax i) hL (hq i)
  let S := fun i => (he i).choose
  let δ := fun i => (he i).choose_spec.choose
  let N := fun i => (he i).choose_spec.choose_spec.choose
  have hev (i) := (he i).choose_spec.choose_spec.choose_spec
  have hS (i) : (S i).Nonempty := (hev i).1
  let A := coefficients H p b δ
  have val (i k) : value (A i) (mass k) =
      baseline (H i) (p i) (b i) (mass k) - δ i := by
    unfold A coefficients value baseline
    dsimp only
    ring
  have hloc (i) : ∃ n, ∀ k ≥ n,
      Local A mass (feasible b r L) (quadratic H) (affine S q) i k := by
    refine ⟨N i, ?_⟩
    intro k hk
    obtain ⟨hbound, hopt, hval⟩ := (hev i).2 k hk
    obtain ⟨a, ha⟩ := hS i
    refine ⟨⟨_, a, ha, rfl⟩, ?_, ?_⟩
    · intro l hl
      rw [val]
      exact hbound l hl
    · intro l
      rw [val]
      constructor
      · intro hl
        have h := (hopt l).mpr hl
        exact ⟨h.1, (hval l h).1⟩
      · rintro ⟨hl, heq⟩
        exact (hopt l).mp ⟨hl, fun l' hl' => (hbound l' hl').trans_eq heq.symm⟩
  have hm (k) : k ≤ mass k := (Nat.le_mul_of_pos_right k hL).trans (Nat.le_add_left _ _)
  obtain ⟨W, w, n, hw, hW, hh⟩ := merge A mass hm (feasible b r L) (quadratic H) (affine S q) hloc
  exact ⟨δ, S, W, w, n, hS, hw, hW, hh⟩
/-- A common period for rational kernels is obtained by multiplying the
individual denominators. The slopes and period are fixed before the lower
bounds or the residue are chosen. -/
theorem rational_family [∀ i, Nonempty (J i)]
    (H : ∀ i, J i → J i → R) (A : ∀ i, J i → J i → ℚ)
    (hA : ∀ i j k, H i j k = A i j k)
    (hs : ∀ i j k, H i j k = H i k j) (hc : ∀ i, Support.Curved (H i)) :
    ∃ (L : ℕ) (p : ∀ i, J i → R) (q : ∀ i, J i → ℤ),
      0 < L ∧ (∀ i j, (q i j : R) = L * p i j) ∧
      (∀ i, simplex (p i)) ∧ (∀ i x, simplex x → form (H i) x ≤ form (H i) (p i)) ∧
      ∀ (b : ∀ i, J i → ℤ) (r : ℕ),
      ∃ (δ : I → R) (S : ∀ i, Finset (J i → ℤ)) (W : Finset I) (w : I) (N : ℕ),
        (∀ i, (S i).Nonempty) ∧ w ∈ W ∧
        (∀ i, i ∈ W ↔ Winner (coefficients H p b δ) i) ∧ ∀ k ≥ N,
          (∀ i, i ∈ W ↔ ∃ x, Global (feasible b r L) (quadratic H) k i x) ∧
          (∀ i x, Global (feasible b r L) (quadratic H) k i x ↔ i ∈ W ∧ affine S q i k x) ∧
          (∀ i x, feasible b r L i k x →
            quadratic H i k x ≤ value (coefficients H p b δ w) (r + k * L)) ∧
          ∀ i x, Global (feasible b r L) (quadratic H) k i x →
            quadratic H i k x = value (coefficients H p b δ w) (r + k * L) := by
  have hex (i) := Support.rational_maximum (A i) (hA i) (hs i) (hc i)
  let p := fun i => Support.liftRat (K := R) (hex i).choose
  let d := fun i => Support.denominator (hex i).choose
  let L := ∏ i, d i
  have h (i) := (hex i).choose_spec.choose_spec
  have hL : 0 < L := Finset.prod_pos fun i _ => (h i).2.2.2.1
  have hint (i) : ∃ q : J i → ℤ, ∀ j, (q j : R) = L * p i j := by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    have he : L = d i * k := hk
    refine ⟨fun j => (k : ℤ) * (hex i).choose_spec.choose j, ?_⟩
    intro j
    rw [Int.cast_mul, Int.cast_natCast, (h i).2.2.2.2 j, he, Nat.cast_mul]
    unfold d p
    ring
  let q := fun i => (hint i).choose
  have hq (i j) : (q i j : R) = L * p i j := (hint i).choose_spec j
  have hp (i) : simplex (p i) := (h i).1
  have hm (i) : ∀ x, simplex x → form (H i) x ≤ form (H i) (p i) := (h i).2.1
  exact ⟨L, p, q, hL, hq, hp, hm, fun b r => merge_quadratics H b r L p q hs hc hp hm hL hq⟩
end Kemeny.Envelope
end EnvelopeSource
noncomputable section MinTailSource
/- Exact negative scores on marked edges and their stable minimizers. -/
namespace Kemeny.MinTail
open Offsets Envelope
variable {E : Type*} [Fintype E] [DecidableEq E]
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
def lengths (b : E → ℤ) (e : E) (m : ℕ) (i : E) : ℤ :=
  b i + if i = e then (m : ℤ) - ∑ j, b j else 0
theorem feasible (b : E → ℤ) (e : E) (m : ℕ) (h : ∑ j, b j ≤ (m : ℤ)) :
    admissible b m (lengths b e m) := by
  constructor
  · simp [lengths, Finset.sum_add_distrib]
  · intro i
    unfold lengths
    split <;> omega
theorem all_min_marks [Nonempty E] (H : E → E → R) (b : E → ℤ) (m : ℕ)
    (hs : ∀ i j, H i j = H j i)
    (hc : ∀ u, ∑ i, u i = 0 → ∑ i, u i ^ 2 ≤ 3 * (-form H u))
    (l : E → ℤ) (hl : minimizes H b m l) : ∃ e, l = lengths b e m := by
  obtain ⟨e,he,h⟩ := minimizes_vertex hs hc hl
  refine ⟨e, funext fun i => ?_⟩
  by_cases hi : i = e
  · subst i
    simpa [lengths] using he
  · simp [lengths, hi, h i hi]
/-- The origin of this affine family need not be feasible. -/
def coeff (H : E → E → R) (b : E → ℤ) (e : E) : Coeff R :=
  let z : E → R := liftInt (lengths b e 0)
  ⟨-H e e, 2 * action H z e, form H z⟩
omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem score (H : E → E → R) (hs : ∀ i j, H i j = H j i)
    (b : E → ℤ) (e : E) (m : ℕ) :
    value (coeff H b e) m = -form H (liftInt (lengths b e m)) := by
  let z : E → R := liftInt (lengths b e 0)
  let y : E → R := fun i => if i = e then 1 else 0
  have heq : (liftInt (K := R) (lengths b e m)) = fun i => z i + (m : R) * y i := by
    funext i
    by_cases hi : i = e <;> simp [z, y, liftInt, lengths, hi]
    ring
  have ha : dot y (action H z) = action H z e := by simp [dot, y]
  have hb : form H y = H e e := by simp [form, dot, action, y]
  rw [heq, form_expand hs, ha, hb]
  change -H e e * (m : R)^2 - 2 * action H z e * m - form H z = _
  ring
variable {I : Type*} [Fintype I]
variable {J : I → Type*} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable [Archimedean R]
/-- One marked edge per candidate suffices. The winning list does not
depend on m, even when several bridge markings tie permanently. -/
theorem bridge_tail (H : ∀ i, J i → J i → R) (b : ∀ i, J i → ℤ)
    (hs : ∀ i x y, H i x y = H i y x) (hmin : ∀ i e, 2 ≤ H i e e)
    (bridge : ∀ i, J i → Prop) (hiff : ∀ i e, H i e e = 2 ↔ bridge i e)
    (hb : ∃ i e, bridge i e) :
    ∃ (β γ : R) (W : Finset (Sigma J)) (N : ℕ), W.Nonempty ∧
      (∀ a ∈ W, bridge a.1 a.2) ∧ ∀ m ≥ N, ∀ a : Sigma J,
      admissible (b a.1) m (lengths (b a.1) a.2 m) ∧
      let q := form (H a.1) (liftInt (lengths (b a.1) a.2 m))
      2 * (m : R)^2 + β * m + γ ≤ q ∧ (q = 2 * (m : R)^2 + β * m + γ ↔ a ∈ W) := by
  classical
  let A := fun a : Sigma J => coeff (H a.1) (b a.1) a.2
  obtain ⟨i,e,he⟩ := hb
  have : Nonempty (Sigma J) := ⟨⟨i,e⟩⟩
  obtain ⟨w,N,hw,h⟩ := eventual_winners A
  have heq (a : Sigma J) (ha : Winner A a) : H a.1 a.2 a.2 = 2 := by
    have hle := (ha ⟨i,e⟩).1
    change -H i e e ≤ -H a.1 a.2 a.2 at hle
    rw [(hiff i e).mpr he] at hle
    exact le_antisymm (neg_le_neg_iff.mp hle) (hmin _ _)
  let s := fun i => (∑ j, b i j).toNat
  refine ⟨(A w).t, (A w).δ, Finset.univ.filter (Winner A),
    max N (Finset.univ.sup s), ⟨w, by simp [hw]⟩, ?_, ?_⟩
  · intro a ha
    exact (hiff _ _).mp (heq a (Finset.mem_filter.mp ha).2)
  intro m hm a
  have hle : s a.1 ≤ m :=
    (Finset.le_sup (f := s) (Finset.mem_univ a.1)).trans ((le_max_right _ _).trans hm)
  unfold s at hle
  refine ⟨feasible _ _ _ (by omega), ?_⟩
  have hval : value (A w) m = -(2 * (m : R)^2 + (A w).t * m + (A w).δ) := by
    have hc : (A w).c = -2 := congrArg Neg.neg (heq w hw)
    unfold value
    rw [hc]
    ring
  have hh := h m ((le_max_left _ _).trans hm) a
  have hv : value (A a) m = -form (H a.1) (liftInt (lengths (b a.1) a.2 m)) :=
    score _ (hs _) _ _ _
  rw [hv, hval, neg_le_neg_iff, neg_inj] at hh
  simpa using hh
end Kemeny.MinTail
end MinTailSource
noncomputable section RowRaySource
namespace Kemeny.Short
open Bounds Four RowBounds RowList RowGraph Roster Offsets
variable {r : Row} {u : Witness} {m : ℕ} {l : E r → ℤ}
def ray (r : Row) (m : ℕ) (i : E r) := MinTail.lengths (B r) i m
theorem sum_b : ∑ i, B r i = (r.b.sum : ℤ) :=
  RowList.total (r:=r) r.b rfl
theorem enough (hl : admissible (B r) m l) : r.b.sum ≤ m := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hl.2 i)
  rw [sum_b,hl.1] at h
  exact_mod_cast h
theorem ray_ok (i : E r) (h : r.b.sum ≤ m) : admissible (B r) m (ray r m i) :=
  MinTail.feasible _ _ _ (by rw [sum_b];exact_mod_cast h)
theorem ray_list (i : E r) (h : r.b.sum ≤ m) :
    ray r m i = unpack r (pointList r.b m i.val) := by
  funext j
  have e : readAt (pointList r.b m i.val) j.val =
      readAt r.b j.val + if j=i then m-r.b.sum else 0 := by
    simp [pointList,readAt,j.isLt,Fin.val_inj]
  rw [ray,MinTail.lengths,sum_b,unpack,e,B]
  split <;> simp [Nat.cast_sub h]
theorem ray_real (i : E r) (h : r.b.sum ≤ m) : liftInt (ray r m i) = point r m i := by
  funext j
  rw [liftInt,ray,MinTail.lengths,sum_b,point,B,valAt,Nat.cast_sub h]
  split <;> simp [Function.comp_def]
theorem ray_score (h : Included r u) (i : E r) (hm : r.b.sum ≤ m) :
    (r.denom : ℝ)*value r u (ray r m i) = rayValue r m i.val := by
  rw [value,ray_real i hm]
  exact ray_value h.2.2.1 h.2.2.2.1 (Four.connected h.2.2.2.1) m i
theorem extreme (h : Included r u) (hl : admissible (B r) m l)
    (ho : ∀ k, admissible (B r) m k → value r u l ≤ value r u k) :
    ∃ i, l = ray r m i := by
  have hw := h.2.2.2.1
  let _ := RowGraph.nonempty hw
  exact MinTail.all_min_marks (table r u) _ _ (Doubling.symmetric _)
    (row_curvature hw (Four.connected hw)) l ⟨hl,ho⟩
theorem from_rays (h : Included r u) (hl : admissible (B r) m l)
    {z : ℝ} (lo : ∀ i, z ≤ value r u (ray r m i)) : z ≤ value r u l := by
  have bound (x) (hx : admissible (B r) m x) (i) : 0 < x i ∧ x i ≤ m := by
    have p (j) := (pos h.2.2.2.1 j).trans_le (hx.2 j)
    exact ⟨p i,(Finset.single_le_sum (fun j _ => (p j).le) (Finset.mem_univ i)).trans_eq hx.1⟩
  let X := {x // admissible (B r) m x}
  let f : X → E r → Fin (m+1) := fun x i =>
    ⟨(x.val i).toNat,Nat.lt_succ_of_le (Int.toNat_le.mpr (bound _ x.prop i).2)⟩
  have fi : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    funext i
    have eq : (a.val i).toNat = (b.val i).toNat := congrArg Fin.val (congrFun e i)
    have := bound _ a.prop i
    have := bound _ b.prop i
    omega
  let _ : Fintype X := Fintype.ofInjective f fi
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ
    (fun a : X => value r u a.val) ⟨⟨l,hl⟩,Finset.mem_univ _⟩
  have he (k) (hk : admissible (B r) m k) := hx ⟨k,hk⟩ (Finset.mem_univ _)
  obtain ⟨i,hi⟩ := extreme h x.prop he
  exact (lo i).trans (hi ▸ he l hl)
theorem by_marks (h : Included r u) (hl : admissible (B r) m l) {z : ℝ}
    {A : E r → Prop} (test : ∀ i, z ≤ value r u (ray r m i) ∧
      (value r u (ray r m i) = z ↔ A i)) :
    z ≤ value r u l ∧ (value r u l = z ↔ ∃ i, A i ∧ l = ray r m i) := by
  have low (k) (hk : admissible (B r) m k) := from_rays h hk (fun i => (test i).1)
  refine ⟨low _ hl,?_,?_⟩
  · intro e
    obtain ⟨i,hi⟩ := extreme h hl (fun k hk => e.symm ▸ low k hk)
    exact ⟨i,(test i).2.mp (hi ▸ e),hi⟩
  rintro ⟨i,ha,rfl⟩
  exact (test i).2.mpr ha
end Kemeny.Short
end RowRaySource
noncomputable section ShortMinSource
namespace Kemeny.Short
open Bounds Four RowBounds RowList RowGraph Roster Offsets
variable {r s : Row} {u v : Witness} {m num den tag : ℕ} {ix : List ℕ}
  {l : E r → ℤ} {k : E s → ℤ}
theorem min_bound (e : (m,num,den,tag,ix) ∈ minima) (h : Included r u)
    (hl : admissible (B r) m l) :
    (num:ℝ)/den ≤ value r u l ∧
    (value r u l = (num:ℝ)/den ↔ ∃ i : E r, (tag = r.tag ∧ i.val ∈ ix) ∧ l = ray r m i) := by
  apply by_marks h hl
  intro i
  have hd : (0:ℝ) < den := by exact_mod_cast (min_info e).1
  have hp : (0:ℝ) < r.denom := by exact_mod_cast (shape h.2.2.1).1
  obtain ⟨a,b⟩ := short_min h.2.2.2.2.2 e (enough hl) i
  rw [div_le_iff₀ hd,eq_div_iff hd.ne',← mul_le_mul_iff_right₀ hp,← mul_right_inj' hp.ne',
    ← mul_assoc,ray_score h i (enough hl),mul_comm (r.denom:ℝ),mul_comm _ (den:ℝ)]
  exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩
theorem min_attained (e : (m,num,den,tag,ix) ∈ minima) :
    ∃ r u l, Included r u ∧ admissible (B r) m l ∧
      value r u l = (num:ℝ)/den := by
  obtain ⟨_,hn,t,b,ht,hm,hw,_⟩ := min_info e
  obtain ⟨r,u,h,hq⟩ := select _ ht
  obtain ⟨he,_,hb⟩ := Prod.mk.inj hq |>.imp_right Prod.mk.inj
  obtain ⟨j,hj⟩ := ix.exists_mem_of_ne_nil hn
  let i : E r := ⟨j,by rw [hb];exact hw _ hj⟩
  have hl := ray_ok (m:=m) i (hb.symm ▸ hm)
  exact ⟨r,u,_,h,hl,(min_bound e h hl).2.mpr ⟨i,⟨he.symm,hj⟩,rfl⟩⟩
theorem min_class (e : (m,num,den,tag,ix) ∈ minima) (h : Included r u) (g : Included s v)
    (hl : admissible (B r) m l) (hk : admissible (B s) m k)
    (a : value r u l = (num:ℝ)/den) (b : value s v k = (num:ℝ)/den) :
    RowIso.Same r u s v l k := by
  obtain ⟨i,⟨he,hx⟩,hi⟩ := (min_bound e h hl).2.mp a
  obtain ⟨j,⟨hf,hy⟩,hj⟩ := (min_bound e g hk).2.mp b
  obtain ⟨_,_,t,z,ht,_,_,ho⟩ := min_info e
  rw [he] at ht
  obtain ⟨ht',hb⟩ := lookup h ht
  obtain ⟨eq,eqb⟩ := same h g (he.symm.trans hf)
  rw [← ht',← hb] at ho
  rw [hi,hj,ray_list i (enough hl),ray_list j (enough hk)]
  apply orbital h.2.2.2.1 g.2.2.2.1 eq ho
  · exact List.mem_map.mpr ⟨_,hx,rfl⟩
  · exact List.mem_map.mpr ⟨_,hy,by rw [eqb]⟩
def tailScore (m : ℕ) : ℝ := 2*(m:ℝ)^2+152*(m:ℝ)/5-178/(3:ℕ)
theorem tail_bound (hm : 18 ≤ m) (h : Included r u) (hl : admissible (B r) m l) :
    tailScore m ≤ value r u l ∧ (value r u l = tailScore m ↔
      ∃ i : E r, (r.tag = 1010102122334354545 ∧ i.val = 4) ∧ l = ray r m i) := by
  apply by_marks h hl
  intro i
  have hp : (0:ℝ) < r.denom := by exact_mod_cast (shape h.2.2.1).1
  obtain ⟨a,b⟩ := tail_min h.2.2.1 m hm i
  have ia : (30*(m:ℝ)*m+456*m)*r.denom ≤ 15*(rayValue r m i.val:ℝ) + 890*r.denom := by
    exact_mod_cast a
  have ib : (30*(m:ℝ)*m+456*m)*r.denom = 15*(rayValue r m i.val:ℝ) + 890*r.denom ↔
      r.tag = 1010102122334354545 ∧ i.val = 4 := by exact_mod_cast b
  rw [← mul_le_mul_iff_right₀ hp,← mul_right_inj' hp.ne',ray_score h i (enough hl),← ib]
  unfold tailScore
  constructor
  · linarith only [ia]
  constructor <;> intro e <;> linarith only [e]
theorem tail_attained (hm : 18 ≤ m) :
    ∃ r u l, Included r u ∧ admissible (B r) m l ∧ value r u l = tailScore m := by
  obtain ⟨r,u,h,hq⟩ := select _ tail_label
  obtain ⟨he,_,hb⟩ := Prod.mk.inj hq |>.imp_right Prod.mk.inj
  let i : E r := ⟨4,by rw [hb]; decide⟩
  have hl := ray_ok (m:=m) i ((shape h.2.2.1).2.2.1.trans hm)
  exact ⟨r,u,_,h,hl,(tail_bound hm h hl).2.mpr ⟨i,⟨he,rfl⟩,rfl⟩⟩
theorem tail_class (hm : 18 ≤ m) (h : Included r u) (g : Included s v)
    (hl : admissible (B r) m l) (hk : admissible (B s) m k)
    (a : value r u l = tailScore m) (b : value s v k = tailScore m) :
    RowIso.Same r u s v l k := by
  obtain ⟨i,⟨he,hx⟩,hi⟩ := (tail_bound hm h hl).2.mp a
  obtain ⟨j,⟨hf,hy⟩,hj⟩ := (tail_bound hm g hk).2.mp b
  obtain ⟨eq,eqb⟩ := same h g (he.trans hf.symm)
  rw [hi,hj,ray_list i (enough hl),ray_list j (enough hk)]
  apply DartPerm.identifies h.2.2.2.1 g.2.2.2.1 eq (p:=List.range u.tails.length)
  · have hz := (lookup h (he.symm ▸ tail_label)).1
    rw [hz]
    decide +kernel
  · rw [hx,hy,eqb]
    apply List.all_eq_true.mpr
    intro k hk
    have := List.mem_range.mp hk
    simp [readAt,this]
end Kemeny.Short
end ShortMinSource
noncomputable section RowOrderSource
namespace Kemeny.Census
variable {V : Type}
abbrev Color := ℕ × List ℕ
abbrev Matrix := List (List ℕ)
def Ordered (c : V → Color) (f : V → ℕ) (l : List V) :=
  ∀ (p : List V) (a b : V) (s : List V), l = p ++ a::b::s → c a = c b → f b ≤ f a
theorem ordered (c : V → Color) (f : V → ℕ) (l : List V) :
    ∃ w, List.Perm w l ∧ w.map c = l.map c ∧ Ordered c f w := by
  classical
  let S := l.permutations.toFinset.filter (fun t => t.map c = l.map c)
  have spec (t) : t ∈ S ↔ List.Perm t l ∧ t.map c = l.map c := by
    simp only [S,Finset.mem_filter,List.mem_toFinset,List.mem_permutations]
  obtain ⟨w,hw,hm⟩ := Finset.exists_max_image S (List.map f)
    ⟨l,(spec _).mpr ⟨List.Perm.refl _,rfl⟩⟩
  obtain ⟨hp,he⟩ := (spec _).mp hw
  refine ⟨w,hp,he,?_⟩
  intro p a b s eq hc
  subst w
  have h := hm (p ++ b::a::s) ((spec _).mpr ⟨
    ((List.Perm.swap a b s).append_left p).trans hp,by
      rw [← he];simp only [List.map_append,List.map_cons,hc]⟩)
  by_contra! hn
  simp only [List.map_append,List.map_cons] at h
  exact not_lt_of_ge h (List.Lex.append_left (· < ·) (.rel hn) _)
def update (c : Color) (x : ℕ) : Color := (c.1-x,x::c.2)
def prev (c : Color) : Color := (c.1 + c.2.headD 0,c.2.tail)
def value (c : Color) := c.2.headD 0
def compatibleNext (c : Color) (ds : List Color) (x : ℕ) (ys : List ℕ) : Bool :=
  match ds, ys with
  | d::_,y::_ => c != d || y ≤ x
  | _,_ => true
def options : List Color → ℕ → List (ℕ × List ℕ × List Color)
  | [], d => if d % 2 == 0 then [(d,[],[])] else []
  | a::t, d => (List.range (min a.1 d + 1)).flatMap fun x =>
    ((options t (d-x)).filter (fun o => compatibleNext a t x o.2.1)).map fun o =>
      (o.1,x::o.2.1,update a x::o.2.2)
theorem allowed (l : List V) (c : V → Color) (f : V → ℕ) (loop : ℕ)
    (he : loop % 2 = 0) (hc : ∀ v ∈ l, f v ≤ (c v).1) (hs : Ordered c f l) :
    (loop,l.map f,l.map (fun v => update (c v) (f v))) ∈
      options (l.map c) (loop+(l.map f).sum) := by
  induction l with
  | nil => simp [options,he]
  | cons a l ih =>
    have ht : Ordered c f l := fun p u v s h => hs (a::p) u v s (by simp [h])
    have h0 := ih (fun v h => hc v (List.mem_cons_of_mem _ h)) ht
    simp only [List.map_cons,List.sum_cons,options,List.mem_flatMap]
    refine ⟨f a,List.mem_range.mpr (Nat.lt_succ_of_le (le_min
      (hc _ List.mem_cons_self) (by omega))),?_⟩
    rw [show loop+(f a+(l.map f).sum)-f a=loop+(l.map f).sum by omega]
    refine List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨h0,?_⟩,rfl⟩
    cases l with
    | nil => rfl
    | cons b t =>
      simp only [List.map_cons,compatibleNext,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq]
      exact or_iff_not_imp_left.mpr fun h => hs [] a b t rfl (not_not.mp h)
end Kemeny.Census
end RowOrderSource
noncomputable section RowGrowthSource
namespace Kemeny.Census
variable {V : Type}
def grid (M : V → V → ℕ) (l : List V) := l.map fun v => l.map (M v)
def extend (d : ℕ) (xs : List ℕ) (m : Matrix) : Matrix :=
  (d::xs) :: List.zipWith List.cons xs m
def grow : ℕ → List Color → List Matrix
  | 0, [] => [[]]
  | n+1, a::ds => (options ds a.1).flatMap fun p =>
    (grow n p.2.2).map (extend p.1 p.2.1)
  | _,_ => []
theorem grid_cons {M : V → V → ℕ} (hs : ∀ x y, M x y = M y x) (a : V) (l : List V) :
    grid M (a::l) = extend (M a a) (l.map (M a)) (grid M l) := by
  have aux (t : List V) : t.map (fun v => M v a :: l.map (M v)) =
      List.zipWith List.cons (t.map (M a)) (t.map (fun v => l.map (M v))) := by
    induction t with
    | nil => rfl
    | cons v t ih => simp only [List.map_cons,List.zipWith_cons_cons,hs v a,ih]
  simp only [grid,List.map_cons,extend,aux,List.zipWith_cons_cons]
theorem undo {c : V → Color} {f : V → ℕ} {u w : List V}
    (hw : w.Perm u) (hf : ∀ v ∈ u, f v ≤ (c v).1)
    (he : w.map (fun v => update (c v) (f v)) = u.map (fun v => update (c v) (f v))) :
    w.map c = u.map c ∧ w.map f = u.map f := by
  have back (l : List V) (hl : l.Perm u) :
      (l.map (fun v => update (c v) (f v))).map prev = l.map c := by
    rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    simp [prev,update,Nat.sub_add_cancel (hf v (hl.mem_iff.mp hv))]
  constructor
  · rw [← back w hw,he,back u (List.Perm.refl _)]
  · simpa [List.map_map,Function.comp_def,value,update] using congrArg (List.map value) he
theorem generate {M : V → V → ℕ} (hs : ∀ x y, M x y = M y x)
    (he : ∀ x, M x x % 2 = 0) (n : ℕ) (l : List V) (c : V → Color)
    (hl : l.length = n) (hc : ∀ x ∈ l, (c x).1 = (l.map (M x)).sum) :
    ∃ w, w.Perm l ∧ w.map c = l.map c ∧ grid M w ∈ grow n (l.map c) := by
  induction n generalizing l c with
  | zero =>
    simp only [List.length_eq_zero_iff] at hl
    subst l
    exact ⟨[],.nil,rfl,List.mem_cons_self⟩
  | succ n ih =>
    cases l with
    | nil => simp at hl
    | cons a t =>
      obtain ⟨u,hu,eu,ou⟩ := ordered c (M a) t
      have hcu (x) (hx : x ∈ a::u) : (c x).1 = M a x + (u.map (M x)).sum := by
        rw [hc x (((hu.cons a).mem_iff).mp hx),List.map_cons,List.sum_cons,hs x a,
            (hu.map (M x)).sum_eq]
      have bound (x) (hx : x ∈ u) : M a x ≤ (c x).1 := by
        rw [hcu x (List.mem_cons_of_mem _ hx)]
        omega
      let d := fun v => update (c v) (M a v)
      have hcd (x) (hx : x ∈ u) : (d x).1 = (u.map (M x)).sum := by
        simp [d,update,hcu x (List.mem_cons_of_mem _ hx)]
      obtain ⟨w,hw,ew,gw⟩ := ih u d (by rw [hu.length_eq];simpa using hl) hcd
      obtain ⟨ec,ef⟩ := undo hw bound ew
      refine ⟨a::w,(hw.trans hu).cons _,by simp [ec,eu],?_⟩
      rw [grid_cons hs,ef,List.map_cons,grow,← eu,hcu a List.mem_cons_self]
      exact List.mem_flatMap.mpr ⟨_,allowed u c (M a) (M a a) (he a) bound ou,
        List.mem_map.mpr ⟨_,gw,rfl⟩⟩
end Kemeny.Census
end RowGrowthSource
noncomputable section Degrees4Source
namespace Kemeny.Census
def split : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, t, _ => if t == 0 then [[]] else []
  | n+1, t, p => ((List.range (t+1)).filter (fun a => p ≤ a+2)).flatMap fun a =>
      (split n (t-a) (a+2)).map (List.cons (a+2))
def profiles := (List.range 6).flatMap fun i => split (i+1) 6 3
def arrays (d : List ℕ) := grow d.length (d.map (fun k => (k,[])))
theorem split_mem (l : List ℕ) {t p : ℕ} (hp : 3 ≤ p)
    (hl : ∀ x ∈ l, p ≤ x) (hs : l.Pairwise (· ≤ ·)) (ht : l.sum = t + 2*l.length) :
    l ∈ split l.length t p := by
  induction l generalizing t p with
  | nil =>
    simp at ht
    subst t
    simp [split]
  | cons a l ih =>
    have h := hl a List.mem_cons_self
    have he : 2*l.length ≤ l.sum := by
      have aux : ∀ xs : List ℕ, (∀ x ∈ xs, p ≤ x) → 2*xs.length ≤ xs.sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs i =>
          intro e
          have := e x List.mem_cons_self
          have := i (fun w hw => e w (List.mem_cons_of_mem _ hw))
          simp only [List.sum_cons,List.length_cons]
          omega
      exact aux _ fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [List.sum_cons,List.length_cons] at ht
    rw [List.length_cons,split]
    refine List.mem_flatMap.mpr ⟨a-2,List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega),decide_eq_true (by omega)⟩,?_⟩
    rw [Nat.sub_add_cancel (show 2 ≤ a by omega)]
    obtain ⟨hq,ho⟩ := List.pairwise_cons.mp hs
    exact List.mem_map.mpr ⟨l,ih (by omega) hq ho (by omega),rfl⟩
theorem profiles_mem {l : List ℕ} (hl : ∀ x ∈ l, 3 ≤ x)
    (hs : l.Pairwise (· ≤ ·)) (ht : l.sum = 6+2*l.length) : l ∈ profiles := by
  have h : 3*l.length ≤ l.sum := by
    calc
      _ = (l.map (fun _ => 3)).sum := by simp [mul_comm]
      _ ≤ _ := by
        have aux : ∀ xs : List ℕ, (∀ x ∈ xs, 3 ≤ x) → (xs.map (fun _ => 3)).sum ≤ xs.sum := by
          intro xs
          induction xs with
          | nil => simp
          | cons x xs ih =>
            intro e
            simp only [List.map_cons,List.sum_cons]
            exact Nat.add_le_add (e _ List.mem_cons_self)
              (ih (fun w hw => e w (List.mem_cons_of_mem _ hw)))
        exact aux _ hl
  have pos : 0 < l.length := by
    cases l with
    | nil => simp at ht
    | cons => simp
  refine List.mem_flatMap.mpr ⟨l.length-1,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel pos]
  exact split_mem l le_rfl hl hs ht
theorem classified {V : Type} (l : List V) (M : V → V → ℕ) (f : V → ℕ)
    (hm : ∀ x y, M x y = M y x) (he : ∀ x, M x x % 2 = 0)
    (hf : ∀ x ∈ l, f x = (l.map (M x)).sum) (hd : ∀ x ∈ l, 3 ≤ f x)
    (ht : (l.map f).sum = 6+2*l.length) :
    ∃ d ∈ profiles, ∃ w, w.Perm l ∧ grid M w ∈ arrays d := by
  let le := fun x y => decide (f x ≤ f y)
  let u := l.mergeSort le
  have hu : u.Perm l := List.mergeSort_perm _ _
  have hs : (u.map f).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    have ho := List.pairwise_mergeSort (le:=le)
      (fun x y z h k => decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true k)))
      (fun x y => by simp [le,le_total]) l
    simpa only [le,decide_eq_true_eq] using ho
  have hp : u.map f ∈ profiles := by
    apply profiles_mem _ hs
    · rw [(hu.map f).sum_eq,ht,List.length_map,hu.length_eq]
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact hd v (hu.mem_iff.mp hv)
  obtain ⟨w,hw,_,gw⟩ := generate hm he u.length u (fun x => (f x,[])) rfl (fun x hx =>
    (hf x (hu.mem_iff.mp hx)).trans (hu.map (M x)).sum_eq.symm)
  exact ⟨u.map f,hp,w,hw.trans hu,by simpa [arrays,Function.comp_def] using gw⟩
theorem list_profiles : profiles =
    [[8],[3,7],[4,6],[5,5],[3,3,6],[3,4,5],[4,4,4],[3,3,3,5],[3,3,4,4],
     [3,3,3,3,4],[3,3,3,3,3,3]] := by decide +kernel
end Kemeny.Census
end Degrees4Source
noncomputable section GraphMatrixSource
namespace Kemeny.Census
open CoreCode Strand DartGraph Doubling
variable {D V : Type} [Fintype D] [DecidableEq V]
def mult (G : DartGraph D V) (x y : V) :=
  ∑ i, if G.tail i = x ∧ G.tail (G.rev i) = y then 1 else 0
theorem mult_symm (G : DartGraph D V) (x y : V) : mult G x y = mult G y x := by
  apply Fintype.sum_equiv G.rev
  intro i
  rw [G.invol]
  simp only [and_comm]
theorem loops {I : Type} [Fintype I] (f : Dart I → V) (x : V) :
    mult (pairedCore f) x x % 2 = 0 := by
  unfold mult
  rw [Fintype.sum_prod_type]
  have eq (i : I) :
      (∑ b : Bool, if (pairedCore f).tail (i,b) = x ∧
         (pairedCore f).tail ((pairedCore f).rev (i,b)) = x then 1 else 0) =
      2 * (if f (i,false) = x ∧ f (i,true) = x then 1 else 0 : ℕ) := by
    rw [Fintype.sum_bool]
    change (if f (i,true) = x ∧ f (i,false) = x then 1 else 0) +
       (if f (i,false) = x ∧ f (i,true) = x then 1 else 0) = _
    simp only [and_comm (a:=f (i,true) = x),two_mul]
  simp_rw [eq]
  rw [← Finset.mul_sum]
  omega
theorem pos_of_dart (G : DartGraph D V) (i : D) :
    0 < mult G (G.tail i) (G.tail (G.rev i)) := by
  rw [mult,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  exact Finset.card_pos.mpr ⟨i,by simp⟩
theorem mass (G : DartGraph D V) (l : List V) (hl : l.Nodup)
    (hc : ∀ i, G.tail i ∈ l) (x : V) : G.degree x = (l.map (mult G x)).sum := by
  rw [← List.sum_toFinset _ hl]
  unfold mult
  rw [Finset.sum_comm]
  have eq (i : D) : (∑ y ∈ l.toFinset, if G.tail i = x ∧ G.tail (G.rev i) = y then 1 else 0) =
      if G.tail i = x then (1:ℕ) else 0 := by
    by_cases h : G.tail i = x <;> simp [h,hc]
  simp_rw [eq]
  simp [degree,outgoing]
theorem degrees_sum (G : DartGraph D V) (l : List V) (hl : l.Nodup)
    (hc : ∀ i, G.tail i ∈ l) : (l.map G.degree).sum = Fintype.card D := by
  rw [← List.sum_toFinset _ hl]
  have eq (x) : G.degree x = ∑ i, if G.tail i = x then 1 else 0 := by
    simp [degree,outgoing]
  simp_rw [eq]
  rw [Finset.sum_comm]
  simp [hc]
theorem generated (c : Code 4) : ∃ d ∈ profiles, ∃ l, l.Nodup ∧
    (∀ v, v ∈ l ↔ v ∈ vertices (gr c)) ∧ grid (mult (gr c)) l ∈ arrays d := by
  let G := gr c
  let l := (vertices G).toList
  have hv (v) : v ∈ l ↔ v ∈ vertices G := Finset.mem_toList
  have hl : l.Nodup := Finset.nodup_toList _
  have hc (i) : G.tail i ∈ l := (hv _).mpr
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,c.prop.2.1 i⟩)
  have hd (v) (h : v ∈ l) : 3 ≤ G.degree v := (Finset.mem_filter.mp ((hv _).mp h)).2
  have ht : (l.map G.degree).sum = 6+2*l.length := by
    have hr : (vertices G).card + 4 = c.val.1.val+1 := c.prop.2.2.2
    rw [degrees_sum G l hl hc,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
      Finset.length_toList]
    omega
  obtain ⟨d,h,w,hw,g⟩ := classified l (mult G) G.degree (mult_symm G) (loops c.val.2)
    (fun x _ => mass G l hl hc x) hd ht
  exact ⟨d,h,w,hw.nodup_iff.mpr hl,fun v => hw.mem_iff.trans (hv v),g⟩
end Kemeny.Census
end GraphMatrixSource
noncomputable section SealsSource
namespace Kemeny.Census
open Four Bounds
def tally (l : List ℕ) (x y : ℕ) : ℕ :=
  ((List.range l.length).map fun i =>
    if readAt l i = x ∧ readAt l (Bounds.rev i) = y then 1 else 0).sum
inductive Seal where
  | cut (s : List ℕ)
  | keep (d : ℕ × List ℕ) (p : List ℕ)
def approve (m : Matrix) : Seal → Bool
  | .cut s =>
    (List.range m.length).any (fun i => i ∈ s) &&
    (List.range m.length).any (fun j => j ∉ s) &&
    (List.range m.length).all (fun i => (List.range m.length).all fun j =>
      (i ∉ s) || j ∈ s || entry m i j == 0)
  | .keep d p =>
    decide (d ∈ ids) && decide p.Nodup && d.2.all (fun x => x ∈ p) &&
    p.length == m.length && grid (tally d.2) p == m
def scan : List Matrix → List Seal → Bool
  | [], [] => true
  | m::ms,t::ts => approve m t && scan ms ts
  | _,_ => false
def done (d : List ℕ) := ∀ m ∈ arrays d, ∃ s, approve m s = true
theorem scan_sound {d : List ℕ} (ts : List Seal) (ht : scan (arrays d) ts = true) : done d := by
  unfold done
  generalize arrays d = ms at *
  induction ms generalizing ts with
  | nil => simp
  | cons m ms ih =>
    cases ts with
    | nil => simp [scan] at ht
    | cons t ts =>
      simp only [scan,Bool.and_eq_true] at ht
      intro a ha
      rcases List.mem_cons.mp ha with rfl|h
      · exact ⟨t,ht.1⟩
      exact ih _ ht.2 a h
end Kemeny.Census
end SealsSource
noncomputable section SealPart0Source
namespace Kemeny.Census
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
theorem cover0 : done [8] := by
  apply scan_sound [
    .keep (100000000, [0, 0, 0, 0, 0, 0, 0, 0]) [0]]
  decide +kernel
end Kemeny.Census
end SealPart0Source
noncomputable section SealPart1Source
namespace Kemeny.Census
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
theorem cover1 : done [3, 7] := by
  apply scan_sound [
    .keep (10001111111, [0, 0, 0, 1, 1, 1, 1, 1, 1, 1]) [0, 1],
    .keep (10101011111, [0, 1, 0, 1, 0, 1, 1, 1, 1, 1]) [0, 1]]
  decide +kernel
end Kemeny.Census
end SealPart1Source
noncomputable section SealPart2Source
namespace Kemeny.Census
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
theorem cover2 : done [4, 6] := by
  apply scan_sound [
    .cut [0],
    .keep (10001011111, [0, 0, 0, 1, 0, 1, 1, 1, 1, 1]) [0, 1],
    .keep (10101010111, [0, 1, 0, 1, 0, 1, 0, 1, 1, 1]) [0, 1]]
  decide +kernel
end Kemeny.Census
end SealPart2Source
noncomputable section SealPart3Source
namespace Kemeny.Census
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
theorem cover3 : done [5, 5] := by
  apply scan_sound [
    .keep (10000011111, [0, 0, 0, 0, 0, 1, 1, 1, 1, 1]) [1, 0],
    .keep (10001010111, [0, 0, 0, 1, 0, 1, 0, 1, 1, 1]) [1, 0],
    .keep (10101010101, [0, 1, 0, 1, 0, 1, 0, 1, 0, 1]) [1, 0]]
  decide +kernel
end Kemeny.Census
end SealPart3Source
noncomputable section SealPart4Source
namespace Kemeny.Census
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
theorem cover4 : done [3, 3, 6] := by
  apply scan_sound [
    .keep (1000211122222, [0, 0, 0, 2, 1, 1, 1, 2, 2, 2, 2, 2]) [1, 0, 2],
    .keep (1000212121222, [0, 0, 0, 2, 1, 2, 1, 2, 1, 2, 2, 2]) [0, 1, 2],
    .keep (1000212121222, [0, 0, 0, 2, 1, 2, 1, 2, 1, 2, 2, 2]) [1, 0, 2],
    .keep (1020202121212, [0, 2, 0, 2, 0, 2, 1, 2, 1, 2, 1, 2]) [1, 0, 2],
    .cut [0, 1],
    .keep (1000112122222, [0, 0, 0, 1, 1, 2, 1, 2, 2, 2, 2, 2]) [0, 1, 2],
    .keep (1000112122222, [0, 0, 0, 1, 1, 2, 1, 2, 2, 2, 2, 2]) [1, 0, 2],
    .keep (1010202121222, [0, 1, 0, 2, 0, 2, 1, 2, 1, 2, 2, 2]) [1, 0, 2],
    .keep (1010102122222, [0, 1, 0, 1, 0, 2, 1, 2, 2, 2, 2, 2]) [1, 0, 2],
    .cut [0, 1]]
  decide +kernel
end Kemeny.Census
end SealPart4Source
noncomputable section SealPart5Source
namespace Kemeny.Census
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
theorem cover5 : done [3, 4, 5] := by
  apply scan_sound [
    .cut [0, 2],
    .keep (1000211121222, [0, 0, 0, 2, 1, 1, 1, 2, 1, 2, 2, 2]) [0, 1, 2],
    .keep (1000212121212, [0, 0, 0, 2, 1, 2, 1, 2, 1, 2, 1, 2]) [0, 1, 2],
    .cut [0, 2],
    .keep (1020202111212, [0, 2, 0, 2, 0, 2, 1, 1, 1, 2, 1, 2]) [0, 1, 2],
    .keep (1000111122222, [0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2]) [0, 1, 2],
    .keep (1000112121222, [0, 0, 0, 1, 1, 2, 1, 2, 1, 2, 2, 2]) [0, 1, 2],
    .keep (1010202111222, [0, 1, 0, 2, 0, 2, 1, 1, 1, 2, 2, 2]) [0, 1, 2],
    .keep (1010202121212, [0, 1, 0, 2, 0, 2, 1, 2, 1, 2, 1, 2]) [0, 1, 2],
    .keep (1010102112222, [0, 1, 0, 1, 0, 2, 1, 1, 2, 2, 2, 2]) [0, 1, 2],
    .keep (1010102121222, [0, 1, 0, 1, 0, 2, 1, 2, 1, 2, 2, 2]) [0, 1, 2],
    .keep (1010101122222, [0, 1, 0, 1, 0, 1, 1, 2, 2, 2, 2, 2]) [0, 1, 2]]
  decide +kernel
end Kemeny.Census
end SealPart5Source
noncomputable section SealPart6Source
namespace Kemeny.Census
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
theorem cover6 : done [4, 4, 4] := by
  apply scan_sound [
    .cut [0],
    .cut [0],
    .cut [0],
    .keep (1000102111222, [0, 0, 0, 1, 0, 2, 1, 1, 1, 2, 2, 2]) [2, 1, 0],
    .keep (1000102121212, [0, 0, 0, 1, 0, 2, 1, 2, 1, 2, 1, 2]) [0, 2, 1],
    .cut [0, 1],
    .keep (1000101121222, [0, 0, 0, 1, 0, 1, 1, 2, 1, 2, 2, 2]) [2, 1, 0],
    .keep (1000101121222, [0, 0, 0, 1, 0, 1, 1, 2, 1, 2, 2, 2]) [1, 2, 0],
    .keep (1010102021212, [0, 1, 0, 1, 0, 2, 0, 2, 1, 2, 1, 2]) [2, 1, 0],
    .keep (1000102121212, [0, 0, 0, 1, 0, 2, 1, 2, 1, 2, 1, 2]) [2, 1, 0],
    .cut [0, 1]]
  decide +kernel
end Kemeny.Census
end SealPart6Source
noncomputable section SealPart7Source
namespace Kemeny.Census
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
theorem cover7 : done [3, 3, 3, 5] := by
  apply scan_sound [
    .keep (100031113222333, [0, 0, 0, 3, 1, 1, 1, 3, 2, 2, 2, 3, 3, 3]) [2, 1, 0, 3],
    .keep (100031113232323, [0, 0, 0, 3, 1, 1, 1, 3, 2, 3, 2, 3, 2, 3]) [1, 0, 2, 3],
    .keep (100031113232323, [0, 0, 0, 3, 1, 1, 1, 3, 2, 3, 2, 3, 2, 3]) [1, 2, 0, 3],
    .cut [0, 3],
    .keep (100011313222333, [0, 0, 0, 1, 1, 3, 1, 3, 2, 2, 2, 3, 3, 3]) [2, 0, 1, 3],
    .keep (100011313222333, [0, 0, 0, 1, 1, 3, 1, 3, 2, 2, 2, 3, 3, 3]) [2, 1, 0, 3],
    .keep (100031213132323, [0, 0, 0, 3, 1, 2, 1, 3, 1, 3, 2, 3, 2, 3]) [0, 2, 1, 3],
    .keep (100031212132333, [0, 0, 0, 3, 1, 2, 1, 2, 1, 3, 2, 3, 3, 3]) [0, 2, 1, 3],
    .cut [0, 3],
    .keep (100031113232323, [0, 0, 0, 3, 1, 1, 1, 3, 2, 3, 2, 3, 2, 3]) [2, 1, 0, 3],
    .cut [0, 3],
    .keep (100011313232323, [0, 0, 0, 1, 1, 3, 1, 3, 2, 3, 2, 3, 2, 3]) [2, 0, 1, 3],
    .keep (100011313232323, [0, 0, 0, 1, 1, 3, 1, 3, 2, 3, 2, 3, 2, 3]) [2, 1, 0, 3],
    .keep (101010313232323, [0, 1, 0, 1, 0, 3, 1, 3, 2, 3, 2, 3, 2, 3]) [2, 1, 0, 3],
    .cut [0, 3],
    .cut [0, 1],
    .cut [0, 1],
    .keep (100011313222333, [0, 0, 0, 1, 1, 3, 1, 3, 2, 2, 2, 3, 3, 3]) [0, 1, 2, 3],
    .keep (100011313232323, [0, 0, 0, 1, 1, 3, 1, 3, 2, 3, 2, 3, 2, 3]) [0, 1, 2, 3],
    .keep (100011213223333, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 3, 3, 3]) [2, 1, 0, 3],
    .keep (100011213232333, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 3, 3, 3]) [0, 1, 2, 3],
    .keep (100011212233333, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 3, 3, 3]) [0, 1, 2, 3],
    .keep (100011313222333, [0, 0, 0, 1, 1, 3, 1, 3, 2, 2, 2, 3, 3, 3]) [1, 0, 2, 3],
    .keep (100011313232323, [0, 0, 0, 1, 1, 3, 1, 3, 2, 3, 2, 3, 2, 3]) [1, 0, 2, 3],
    .keep (100031213132323, [0, 0, 0, 3, 1, 2, 1, 3, 1, 3, 2, 3, 2, 3]) [2, 1, 0, 3],
    .keep (100011213232333, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 3, 3, 3]) [2, 1, 0, 3],
    .keep (101020313132323, [0, 1, 0, 2, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3]) [2, 0, 1, 3],
    .keep (101010213232333, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 3, 3, 3]) [2, 0, 1, 3],
    .keep (100011213223333, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 3, 3, 3]) [1, 2, 0, 3],
    .keep (100011213232333, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 3, 3, 3]) [1, 0, 2, 3],
    .keep (100011213232333, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 3, 3, 3]) [1, 2, 0, 3],
    .keep (101020313132323, [0, 1, 0, 2, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3]) [0, 2, 1, 3],
    .keep (101020312132333, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 3, 3, 3]) [2, 1, 0, 3],
    .keep (101010212233333, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 3, 3, 3]) [2, 1, 0, 3],
    .keep (100031212132333, [0, 0, 0, 3, 1, 2, 1, 2, 1, 3, 2, 3, 3, 3]) [2, 1, 0, 3],
    .keep (101010313232323, [0, 1, 0, 1, 0, 3, 1, 3, 2, 3, 2, 3, 2, 3]) [1, 0, 2, 3],
    .keep (100011212233333, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 3, 3, 3]) [2, 1, 0, 3],
    .keep (101010213232333, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 3, 3, 3]) [1, 0, 2, 3],
    .keep (100011212233333, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 3, 3, 3]) [1, 2, 0, 3],
    .keep (101010213232333, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 3, 3, 3]) [0, 1, 2, 3],
    .keep (101010212233333, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 3, 3, 3]) [1, 0, 2, 3],
    .cut [0, 1],
    .cut [0, 1]]
  decide +kernel
end Kemeny.Census
end SealPart7Source
noncomputable section SealPart8Source
namespace Kemeny.Census
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
theorem cover8 : done [3, 3, 4, 4] := by
  apply scan_sound [
    .keep (100021113222333, [0, 0, 0, 2, 1, 1, 1, 3, 2, 2, 2, 3, 3, 3]) [1, 0, 3, 2],
    .keep (100021113232323, [0, 0, 0, 2, 1, 1, 1, 3, 2, 3, 2, 3, 2, 3]) [1, 0, 3, 2],
    .keep (100021313132223, [0, 0, 0, 2, 1, 3, 1, 3, 1, 3, 2, 2, 2, 3]) [0, 1, 2, 3],
    .cut [0, 1, 2],
    .keep (100021112232333, [0, 0, 0, 2, 1, 1, 1, 2, 2, 3, 2, 3, 3, 3]) [1, 0, 2, 3],
    .keep (100021213132233, [0, 0, 0, 2, 1, 2, 1, 3, 1, 3, 2, 2, 3, 3]) [0, 1, 2, 3],
    .keep (100021213132323, [0, 0, 0, 2, 1, 2, 1, 3, 1, 3, 2, 3, 2, 3]) [0, 1, 2, 3],
    .keep (100021212132333, [0, 0, 0, 2, 1, 2, 1, 2, 1, 3, 2, 3, 3, 3]) [0, 1, 2, 3],
    .cut [0, 1, 2],
    .keep (100021213132233, [0, 0, 0, 2, 1, 2, 1, 3, 1, 3, 2, 2, 3, 3]) [1, 0, 3, 2],
    .keep (100021213132323, [0, 0, 0, 2, 1, 2, 1, 3, 1, 3, 2, 3, 2, 3]) [1, 0, 3, 2],
    .keep (102020212131333, [0, 2, 0, 2, 0, 2, 1, 2, 1, 3, 1, 3, 3, 3]) [1, 0, 3, 2],
    .keep (100021212132333, [0, 0, 0, 2, 1, 2, 1, 2, 1, 3, 2, 3, 3, 3]) [1, 0, 2, 3],
    .keep (102020312131323, [0, 2, 0, 2, 0, 3, 1, 2, 1, 3, 1, 3, 2, 3]) [1, 0, 3, 2],
    .keep (102020312121333, [0, 2, 0, 2, 0, 3, 1, 2, 1, 2, 1, 3, 3, 3]) [1, 0, 2, 3],
    .keep (100021313132223, [0, 0, 0, 2, 1, 3, 1, 3, 1, 3, 2, 2, 2, 3]) [1, 0, 3, 2],
    .keep (102020213131323, [0, 2, 0, 2, 0, 2, 1, 3, 1, 3, 1, 3, 2, 3]) [1, 0, 3, 2],
    .cut [0, 1, 2],
    .keep (102020212131333, [0, 2, 0, 2, 0, 2, 1, 2, 1, 3, 1, 3, 3, 3]) [0, 1, 2, 3],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .keep (100011213222333, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 2, 3, 3, 3]) [0, 1, 3, 2],
    .keep (100011213232323, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 3, 2, 3]) [0, 1, 3, 2],
    .cut [0, 1, 2],
    .keep (100011212232333, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 3]) [0, 1, 2, 3],
    .keep (100011213222333, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 2, 3, 3, 3]) [1, 0, 3, 2],
    .keep (100011213232323, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 3, 2, 3]) [1, 0, 3, 2],
    .keep (101020312132233, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 2, 3, 3]) [1, 0, 3, 2],
    .keep (101020312132323, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 3, 2, 3]) [1, 0, 3, 2],
    .keep (101020212132333, [0, 1, 0, 2, 0, 2, 1, 2, 1, 3, 2, 3, 3, 3]) [1, 0, 2, 3],
    .cut [0, 1, 2],
    .keep (100011212232333, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 3]) [1, 0, 2, 3],
    .keep (101020213132233, [0, 1, 0, 2, 0, 2, 1, 3, 1, 3, 2, 2, 3, 3]) [1, 0, 3, 2],
    .keep (101020213132323, [0, 1, 0, 2, 0, 2, 1, 3, 1, 3, 2, 3, 2, 3]) [1, 0, 3, 2],
    .keep (101020212132333, [0, 1, 0, 2, 0, 2, 1, 2, 1, 3, 2, 3, 3, 3]) [0, 1, 2, 3],
    .cut [0, 1, 2],
    .keep (101010213222333, [0, 1, 0, 1, 0, 2, 1, 3, 2, 2, 2, 3, 3, 3]) [1, 0, 3, 2],
    .keep (101010213232323, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 3, 2, 3]) [1, 0, 3, 2],
    .cut [0, 1, 2],
    .keep (101010212232333, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 2, 3, 3, 3]) [1, 0, 2, 3],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1]]
  decide +kernel
end Kemeny.Census
end SealPart8Source
noncomputable section SealPart9Source
namespace Kemeny.Census
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
theorem cover9 : done [3, 3, 3, 3, 4] := by
  apply scan_sound [
    .keep (10004111422243334, [0, 0, 0, 4, 1, 1, 1, 4, 2, 2, 2, 4, 3, 3, 3, 4]) [3, 2, 1, 0, 4],
    .cut [0, 1, 4],
    .keep (10001141422243334, [0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 4, 3, 3, 3, 4]) [3, 2, 0, 1, 4],
    .keep (10001141422243334, [0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 4, 3, 3, 3, 4]) [3, 2, 1, 0, 4],
    .keep (10004111423232434, [0, 0, 0, 4, 1, 1, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4]) [1, 0, 3, 2, 4],
    .cut [0, 1, 4],
    .cut [0, 1, 4],
    .cut [0, 1, 4],
    .cut [0, 3, 4],
    .cut [0, 3, 4],
    .keep (10001141422243334, [0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 4, 3, 3, 3, 4]) [3, 0, 1, 2, 4],
    .keep (10001121422333444, [0, 0, 0, 1, 1, 2, 1, 4, 2, 2, 3, 3, 3, 4, 4, 4]) [3, 2, 1, 0, 4],
    .keep (10001121424243334, [0, 0, 0, 1, 1, 2, 1, 4, 2, 4, 2, 4, 3, 3, 3, 4]) [3, 0, 1, 2, 4],
    .keep (10001121224333444, [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 3, 3, 4, 4, 4]) [3, 0, 1, 2, 4],
    .keep (10001141422243334, [0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 4, 3, 3, 3, 4]) [3, 1, 0, 2, 4],
    .keep (10001121424243334, [0, 0, 0, 1, 1, 2, 1, 4, 2, 4, 2, 4, 3, 3, 3, 4]) [3, 2, 1, 0, 4],
    .keep (10004121213243434, [0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 4, 3, 4, 3, 4]) [0, 3, 1, 2, 4],
    .keep (10001121422333444, [0, 0, 0, 1, 1, 2, 1, 4, 2, 2, 3, 3, 3, 4, 4, 4]) [3, 1, 2, 0, 4],
    .keep (10001121424243334, [0, 0, 0, 1, 1, 2, 1, 4, 2, 4, 2, 4, 3, 3, 3, 4]) [3, 1, 0, 2, 4],
    .keep (10001121424243334, [0, 0, 0, 1, 1, 2, 1, 4, 2, 4, 2, 4, 3, 3, 3, 4]) [3, 1, 2, 0, 4],
    .keep (10004121314232434, [0, 0, 0, 4, 1, 2, 1, 3, 1, 4, 2, 3, 2, 4, 3, 4]) [0, 3, 2, 1, 4],
    .keep (10004121213233444, [0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 3, 3, 4, 4, 4]) [0, 3, 2, 1, 4],
    .keep (10004111423232434, [0, 0, 0, 4, 1, 1, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4]) [1, 3, 2, 0, 4],
    .keep (10001121224333444, [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 3, 3, 4, 4, 4]) [3, 2, 1, 0, 4],
    .keep (10004121213243434, [0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 4, 3, 4, 3, 4]) [0, 2, 1, 3, 4],
    .keep (10001121224333444, [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 3, 3, 4, 4, 4]) [3, 1, 2, 0, 4],
    .keep (10004121213243434, [0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 4, 3, 4, 3, 4]) [0, 1, 2, 3, 4],
    .keep (10004121213233444, [0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 3, 3, 4, 4, 4]) [0, 2, 1, 3, 4],
    .cut [0, 3, 4],
    .cut [0, 3, 4],
    .cut [0, 1, 4],
    .cut [0, 1, 4],
    .cut [0, 3, 4],
    .keep (10001121422343434, [0, 0, 0, 1, 1, 2, 1, 4, 2, 2, 3, 4, 3, 4, 3, 4]) [3, 2, 1, 0, 4],
    .keep (10001121224343434, [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4]) [3, 0, 1, 2, 4],
    .keep (10001121422343434, [0, 0, 0, 1, 1, 2, 1, 4, 2, 2, 3, 4, 3, 4, 3, 4]) [3, 1, 2, 0, 4],
    .keep (10101021224343434, [0, 1, 0, 1, 0, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4]) [3, 2, 1, 0, 4],
    .keep (10001121224343434, [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4]) [3, 2, 1, 0, 4],
    .keep (10001121224343434, [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4]) [3, 1, 2, 0, 4],
    .keep (10101021224343434, [0, 1, 0, 1, 0, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4]) [3, 1, 0, 2, 4],
    .cut [0, 3, 4],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .keep (10001141422243334, [0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 4, 3, 3, 3, 4]) [0, 1, 3, 2, 4],
    .cut [0, 1, 4],
    .keep (10001141422233434, [0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 3, 3, 4, 3, 4]) [2, 3, 0, 1, 4],
    .keep (10001141422233434, [0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 3, 3, 4, 3, 4]) [2, 3, 1, 0, 4],
    .keep (10001141423232434, [0, 0, 0, 1, 1, 4, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4]) [0, 1, 3, 2, 4],
    .cut [0, 1, 4],
    .keep (10001121422333444, [0, 0, 0, 1, 1, 2, 1, 4, 2, 2, 3, 3, 3, 4, 4, 4]) [2, 1, 0, 3, 4],
    .keep (10001121422343434, [0, 0, 0, 1, 1, 2, 1, 4, 2, 2, 3, 4, 3, 4, 3, 4]) [2, 1, 0, 3, 4],
    .keep (10001121424243334, [0, 0, 0, 1, 1, 2, 1, 4, 2, 4, 2, 4, 3, 3, 3, 4]) [0, 1, 2, 3, 4],
    .keep (10001121423243344, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 4, 3, 3, 4, 4]) [3, 2, 1, 0, 4],
    .keep (10001121423243434, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4]) [0, 1, 2, 3, 4],
    .keep (10001121423233444, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 3, 3, 4, 4, 4]) [0, 1, 2, 3, 4],
    .cut [0, 1, 2, 3],
    .keep (10001121322343444, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 4, 4, 4]) [2, 1, 0, 3, 4],
    .keep (10001121322343444, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 4, 4, 4]) [2, 1, 3, 0, 4],
    .keep (10001121324243434, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 4]) [0, 1, 3, 2, 4],
    .keep (10001121323243444, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 4]) [0, 1, 3, 2, 4],
    .cut [0, 1, 2, 3],
    .keep (10001121224333444, [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 3, 3, 4, 4, 4]) [0, 1, 2, 3, 4],
    .keep (10001121224343434, [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4]) [0, 1, 2, 3, 4],
    .cut [0, 1, 2, 3],
    .keep (10001121223343444, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 4]) [0, 1, 2, 3, 4],
    .keep (10001141422243334, [0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 4, 3, 3, 3, 4]) [1, 0, 3, 2, 4],
    .cut [0, 1, 4],
    .keep (10001141422233434, [0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 3, 3, 4, 3, 4]) [3, 2, 0, 1, 4],
    .keep (10001141422233434, [0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 3, 3, 4, 3, 4]) [3, 2, 1, 0, 4],
    .keep (10001141423232434, [0, 0, 0, 1, 1, 4, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4]) [1, 0, 3, 2, 4],
    .cut [0, 1, 4],
    .cut [0, 1, 4],
    .cut [0, 1, 4],
    .keep (10001121424243334, [0, 0, 0, 1, 1, 2, 1, 4, 2, 4, 2, 4, 3, 3, 3, 4]) [2, 1, 0, 3, 4],
    .keep (10001121423243434, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4]) [3, 2, 1, 0, 4],
    .keep (10101021423243434, [0, 1, 0, 1, 0, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4]) [3, 2, 0, 1, 4],
    .keep (10001121322343444, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 4, 4, 4]) [3, 1, 2, 0, 4],
    .keep (10001121324243434, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 4]) [3, 1, 0, 2, 4],
    .keep (10001121324243434, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 4]) [3, 1, 2, 0, 4],
    .keep (10102031214243434, [0, 1, 0, 2, 0, 3, 1, 2, 1, 4, 2, 4, 3, 4, 3, 4]) [3, 0, 2, 1, 4],
    .keep (10101021223343444, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 4]) [3, 2, 1, 0, 4],
    .keep (10004121213243434, [0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 4, 3, 4, 3, 4]) [3, 1, 2, 0, 4],
    .keep (10001121223343444, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 4]) [3, 2, 1, 0, 4],
    .keep (10101021324243434, [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 4]) [3, 1, 0, 2, 4],
    .keep (10001121422333444, [0, 0, 0, 1, 1, 2, 1, 4, 2, 2, 3, 3, 3, 4, 4, 4]) [1, 2, 0, 3, 4],
    .keep (10001121422343434, [0, 0, 0, 1, 1, 2, 1, 4, 2, 2, 3, 4, 3, 4, 3, 4]) [1, 2, 0, 3, 4],
    .keep (10001121424243334, [0, 0, 0, 1, 1, 2, 1, 4, 2, 4, 2, 4, 3, 3, 3, 4]) [1, 0, 2, 3, 4],
    .keep (10001121423243344, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 4, 3, 3, 4, 4]) [2, 3, 1, 0, 4],
    .keep (10001121423243434, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4]) [1, 0, 2, 3, 4],
    .keep (10001121423233444, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 3, 3, 4, 4, 4]) [1, 0, 2, 3, 4],
    .keep (10001121424243334, [0, 0, 0, 1, 1, 2, 1, 4, 2, 4, 2, 4, 3, 3, 3, 4]) [1, 2, 0, 3, 4],
    .keep (10001121423243434, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4]) [2, 3, 1, 0, 4],
    .keep (10101021423243434, [0, 1, 0, 1, 0, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4]) [2, 3, 0, 1, 4],
    .keep (10001121423243344, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 4, 3, 3, 4, 4]) [2, 1, 3, 0, 4],
    .keep (10001121423243434, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4]) [1, 2, 0, 3, 4],
    .keep (10001121423243434, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4]) [2, 1, 3, 0, 4],
    .keep (10102041314232434, [0, 1, 0, 2, 0, 4, 1, 3, 1, 4, 2, 3, 2, 4, 3, 4]) [3, 2, 1, 0, 4],
    .keep (10101021323243444, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 4]) [3, 2, 1, 0, 4],
    .keep (10001121423233444, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 3, 3, 4, 4, 4]) [1, 2, 0, 3, 4],
    .keep (10101021423243434, [0, 1, 0, 1, 0, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4]) [2, 0, 3, 1, 4],
    .keep (10101021323243444, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 4]) [3, 1, 2, 0, 4],
    .keep (10004121314232434, [0, 0, 0, 4, 1, 2, 1, 3, 1, 4, 2, 3, 2, 4, 3, 4]) [3, 2, 1, 0, 4],
    .keep (10001121323243444, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 4]) [3, 2, 1, 0, 4],
    .keep (10102031214243434, [0, 1, 0, 2, 0, 3, 1, 2, 1, 4, 2, 4, 3, 4, 3, 4]) [2, 1, 0, 3, 4],
    .keep (10001121323243444, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 4]) [3, 1, 2, 0, 4],
    .keep (10102031214243434, [0, 1, 0, 2, 0, 3, 1, 2, 1, 4, 2, 4, 3, 4, 3, 4]) [2, 0, 1, 3, 4],
    .keep (10102031213243444, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 4, 3, 4, 4, 4]) [3, 1, 0, 2, 4],
    .keep (10004121213233444, [0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 3, 3, 4, 4, 4]) [3, 2, 1, 0, 4],
    .keep (10101021224343434, [0, 1, 0, 1, 0, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4]) [2, 1, 0, 3, 4],
    .cut [0, 1, 2, 3],
    .keep (10001121322343444, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 4, 4, 4]) [1, 2, 0, 3, 4],
    .keep (10001121322343444, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 4, 4, 4]) [1, 2, 3, 0, 4],
    .keep (10001121324243434, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 4]) [1, 0, 3, 2, 4],
    .keep (10001121323243444, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 4]) [1, 0, 3, 2, 4],
    .cut [0, 1, 2, 3],
    .keep (10001121322343444, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 4, 4, 4]) [1, 3, 2, 0, 4],
    .keep (10001121324243434, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 4]) [1, 3, 0, 2, 4],
    .keep (10001121324243434, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 4]) [1, 3, 2, 0, 4],
    .keep (10102031214243434, [0, 1, 0, 2, 0, 3, 1, 2, 1, 4, 2, 4, 3, 4, 3, 4]) [0, 3, 2, 1, 4],
    .keep (10101021223343444, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 4]) [2, 3, 1, 0, 4],
    .keep (10001121323243444, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 4]) [1, 3, 2, 0, 4],
    .keep (10102031214243434, [0, 1, 0, 2, 0, 3, 1, 2, 1, 4, 2, 4, 3, 4, 3, 4]) [0, 2, 1, 3, 4],
    .keep (10102031213243444, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 4, 3, 4, 4, 4]) [1, 3, 0, 2, 4],
    .keep (10102031213243444, [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 4, 3, 4, 4, 4]) [1, 0, 3, 2, 4],
    .cut [0, 1, 2, 3],
    .cut [0, 1, 2, 3],
    .keep (10101021223343444, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 4]) [2, 1, 0, 3, 4],
    .keep (10004111423232434, [0, 0, 0, 4, 1, 1, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4]) [3, 2, 1, 0, 4],
    .cut [0, 1, 4],
    .keep (10001141423232434, [0, 0, 0, 1, 1, 4, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4]) [3, 2, 0, 1, 4],
    .keep (10001141423232434, [0, 0, 0, 1, 1, 4, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4]) [3, 2, 1, 0, 4],
    .keep (10101041423232434, [0, 1, 0, 1, 0, 4, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4]) [3, 2, 1, 0, 4],
    .cut [0, 1, 4],
    .keep (10001121224333444, [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 3, 3, 4, 4, 4]) [2, 1, 0, 3, 4],
    .keep (10001121224343434, [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4]) [2, 1, 0, 3, 4],
    .keep (10004121213243434, [0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 4, 3, 4, 3, 4]) [2, 1, 3, 0, 4],
    .keep (10001121423233444, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 3, 3, 4, 4, 4]) [3, 2, 1, 0, 4],
    .keep (10101021423243434, [0, 1, 0, 1, 0, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4]) [1, 0, 2, 3, 4],
    .keep (10101021423233444, [0, 1, 0, 1, 0, 2, 1, 4, 2, 3, 2, 3, 3, 4, 4, 4]) [3, 2, 0, 1, 4],
    .keep (10001121224333444, [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 3, 3, 4, 4, 4]) [1, 2, 0, 3, 4],
    .keep (10001121224343434, [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4]) [1, 2, 0, 3, 4],
    .keep (10004121213243434, [0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 4, 3, 4, 3, 4]) [1, 2, 3, 0, 4],
    .keep (10001121423233444, [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 3, 3, 4, 4, 4]) [2, 3, 1, 0, 4],
    .keep (10101021423243434, [0, 1, 0, 1, 0, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4]) [0, 1, 2, 3, 4],
    .keep (10101021423233444, [0, 1, 0, 1, 0, 2, 1, 4, 2, 3, 2, 3, 3, 4, 4, 4]) [2, 3, 0, 1, 4],
    .cut [0, 1, 2, 3],
    .keep (10001121223343444, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 4]) [1, 2, 0, 3, 4],
    .keep (10001121223343444, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 4]) [2, 1, 3, 0, 4],
    .keep (10101021324243434, [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 4]) [1, 0, 3, 2, 4],
    .keep (10101021323243444, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 4]) [1, 0, 3, 2, 4],
    .cut [0, 1, 2, 3],
    .keep (10004121213233444, [0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 3, 3, 4, 4, 4]) [2, 1, 3, 0, 4],
    .keep (10101021224343434, [0, 1, 0, 1, 0, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4]) [1, 0, 2, 3, 4],
    .cut [0, 1, 2, 3],
    .keep (10101021223343444, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 4]) [1, 0, 2, 3, 4],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1]]
  decide +kernel
end Kemeny.Census
end SealPart9Source
noncomputable section SealPart10Source
namespace Kemeny.Census
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
theorem cover10 : done [3, 3, 3, 3, 3, 3] := by
  apply scan_sound [
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1, 2, 3],
    .cut [0, 1, 2, 3],
    .keep (1000112132234354455, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 4, 5, 5]) [5, 3, 4, 1, 2, 0],
    .keep (1000112132234354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 5, 4, 5]) [2, 1, 0, 3, 5, 4],
    .keep (1000112122334354455, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 4, 5, 5]) [5, 3, 4, 2, 1, 0],
    .keep (1000112132234354455, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 4, 5, 5]) [5, 3, 1, 4, 2, 0],
    .keep (1000112132234354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 5, 4, 5]) [2, 1, 3, 0, 5, 4],
    .keep (1000112132425343545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5]) [0, 1, 3, 2, 5, 4],
    .keep (1000112132424343555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 5, 5, 5]) [5, 3, 1, 4, 2, 0],
    .keep (1000112122334354455, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 4, 5, 5]) [5, 3, 2, 4, 1, 0],
    .keep (1000112132424353545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 5, 3, 5, 4, 5]) [0, 1, 3, 2, 5, 4],
    .keep (1000112132424343555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 5, 5, 5]) [5, 3, 4, 1, 2, 0],
    .keep (1000112132324354455, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 4, 5, 5]) [5, 3, 2, 1, 4, 0],
    .keep (1000112132324354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5]) [0, 1, 3, 2, 5, 4],
    .keep (1000112132324344555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 5, 5, 5]) [5, 4, 3, 2, 1, 0],
    .cut [0, 1, 2, 3],
    .cut [0, 1, 2, 3],
    .cut [0, 1, 2, 3],
    .cut [0, 1, 2, 3],
    .keep (1000112122334354455, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 4, 5, 5]) [0, 1, 2, 3, 5, 4],
    .keep (1000112122334354545, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 5, 4, 5]) [0, 1, 2, 3, 5, 4],
    .keep (1000112122334344555, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 5, 5, 5]) [5, 4, 3, 2, 1, 0],
    .cut [0, 1, 2, 3],
    .cut [0, 1, 2, 3],
    .keep (1000112132234354455, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 4, 5, 5]) [3, 5, 4, 1, 2, 0],
    .keep (1000112132234354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 5, 4, 5]) [1, 2, 0, 3, 5, 4],
    .keep (1000112122334354455, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 4, 5, 5]) [3, 5, 4, 2, 1, 0],
    .keep (1000112132234354455, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 4, 5, 5]) [3, 5, 1, 4, 2, 0],
    .keep (1000112132234354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 5, 4, 5]) [1, 2, 3, 0, 5, 4],
    .keep (1000112132425343545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5]) [1, 0, 3, 2, 5, 4],
    .keep (1000112132424343555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 5, 5, 5]) [3, 5, 1, 4, 2, 0],
    .keep (1000112122334354455, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 4, 5, 5]) [3, 5, 2, 4, 1, 0],
    .keep (1000112132424353545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 5, 3, 5, 4, 5]) [1, 0, 3, 2, 5, 4],
    .keep (1000112132424343555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 5, 5, 5]) [3, 5, 4, 1, 2, 0],
    .keep (1000112132324354455, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 4, 5, 5]) [3, 5, 2, 1, 4, 0],
    .keep (1000112132324354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5]) [1, 0, 3, 2, 5, 4],
    .keep (1000112132324344555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 5, 5, 5]) [4, 5, 3, 2, 1, 0],
    .cut [0, 1, 2, 3],
    .cut [0, 1, 2, 3],
    .keep (1000112132234354455, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 4, 5, 5]) [3, 1, 5, 4, 2, 0],
    .keep (1000112132234354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 5, 4, 5]) [1, 3, 2, 0, 5, 4],
    .keep (1000112132425343545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5]) [1, 3, 0, 2, 5, 4],
    .keep (1000112132424343555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 5, 5, 5]) [3, 1, 5, 4, 2, 0],
    .keep (1000112132425343545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5]) [1, 3, 2, 0, 5, 4],
    .keep (1010203141524253435, [0, 1, 0, 2, 0, 3, 1, 4, 1, 5, 2, 4, 2, 5, 3, 4, 3, 5]) [5, 3, 2, 1, 4, 0],
    .keep (1000112132424343555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 5, 5, 5]) [3, 1, 4, 5, 2, 0],
    .keep (1010102132324354545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5]) [3, 2, 5, 1, 4, 0],
    .keep (1010203121425343545, [0, 1, 0, 2, 0, 3, 1, 2, 1, 4, 2, 5, 3, 4, 3, 5, 4, 5]) [5, 2, 4, 3, 1, 0],
    .keep (1000112132425343545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5]) [3, 1, 5, 4, 2, 0],
    .keep (1000112132234354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 5, 4, 5]) [3, 1, 5, 4, 2, 0],
    .keep (1010102122334354545, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 5, 4, 5]) [3, 2, 5, 4, 1, 0],
    .keep (1000112122334354455, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 4, 5, 5]) [3, 2, 5, 4, 1, 0],
    .keep (1000112132424353545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 5, 3, 5, 4, 5]) [1, 3, 0, 2, 5, 4],
    .keep (1000112132424343555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 5, 5, 5]) [3, 4, 5, 1, 2, 0],
    .keep (1000112132424353545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 5, 3, 5, 4, 5]) [1, 3, 2, 0, 5, 4],
    .keep (1010102132324354545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5]) [3, 5, 1, 2, 4, 0],
    .keep (1000112132424343555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 5, 5, 5]) [3, 4, 1, 5, 2, 0],
    .keep (1010102132324354545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5]) [3, 5, 2, 1, 4, 0],
    .keep (1010102132425343545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5]) [3, 1, 5, 4, 0, 2],
    .keep (1000112132324354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5]) [3, 5, 1, 2, 4, 0],
    .keep (1000112132324354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5]) [3, 5, 2, 1, 4, 0],
    .keep (1000112122334354545, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 5, 4, 5]) [3, 2, 5, 4, 1, 0],
    .keep (1000112132324354455, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 4, 5, 5]) [3, 2, 1, 5, 4, 0],
    .keep (1000112132324354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5]) [1, 3, 2, 0, 5, 4],
    .keep (1000112132324354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5]) [3, 1, 2, 5, 0, 4],
    .keep (1010203121425343545, [0, 1, 0, 2, 0, 3, 1, 2, 1, 4, 2, 5, 3, 4, 3, 5, 4, 5]) [5, 4, 3, 2, 1, 0],
    .keep (1000112132324354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5]) [3, 2, 1, 5, 4, 0],
    .keep (1000112132324344555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 5, 5, 5]) [4, 3, 2, 5, 1, 0],
    .keep (1010102132425343545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5]) [3, 5, 4, 1, 2, 0],
    .keep (1000112132425343545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5]) [3, 5, 4, 1, 2, 0],
    .keep (1000112132324344555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 5, 5, 5]) [3, 4, 2, 1, 5, 0],
    .keep (1010102132425343545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5]) [5, 3, 4, 2, 1, 0],
    .keep (1000112132425343545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5]) [5, 3, 4, 2, 1, 0],
    .keep (1000112132324344555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 5, 5, 5]) [3, 2, 4, 1, 5, 0],
    .keep (1010102132425343545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5]) [5, 4, 3, 2, 1, 0],
    .keep (1000112132425343545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5]) [5, 4, 3, 2, 1, 0],
    .cut [0, 1, 2, 3],
    .cut [0, 1, 2, 3],
    .cut [0, 1, 2, 3],
    .cut [0, 1, 2, 3],
    .keep (1000112132234354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 5, 4, 5]) [3, 5, 4, 1, 2, 0],
    .keep (1010102122334354545, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 5, 4, 5]) [3, 5, 4, 2, 1, 0],
    .keep (1000112122334354545, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 5, 4, 5]) [3, 5, 4, 2, 1, 0],
    .cut [0, 1, 2, 3],
    .cut [0, 1, 2, 3],
    .keep (1000112122334354455, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 4, 5, 5]) [1, 2, 0, 3, 5, 4],
    .keep (1000112122334354545, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 5, 4, 5]) [1, 2, 0, 3, 5, 4],
    .keep (1000112122334344555, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 5, 5, 5]) [4, 3, 5, 2, 1, 0],
    .keep (1000112122334354455, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 4, 5, 5]) [2, 1, 3, 0, 5, 4],
    .keep (1000112122334354545, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 5, 4, 5]) [2, 1, 3, 0, 5, 4],
    .keep (1010102132425343545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5]) [1, 0, 3, 2, 5, 4],
    .keep (1000112132424353545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 5, 3, 5, 4, 5]) [3, 5, 1, 4, 2, 0],
    .keep (1000112122334344555, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 5, 5, 5]) [3, 4, 2, 5, 1, 0],
    .keep (1010102132424353545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 4, 3, 5, 3, 5, 4, 5]) [5, 3, 4, 1, 2, 0],
    .keep (1000112132424353545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 5, 3, 5, 4, 5]) [5, 3, 4, 1, 2, 0],
    .keep (1000112132424343555, [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 5, 5, 5]) [4, 2, 3, 1, 5, 0],
    .keep (1010102132324354545, [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5]) [5, 4, 3, 2, 1, 0],
    .keep (1000112132324354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5]) [5, 4, 3, 2, 1, 0],
    .cut [0, 1, 2, 3],
    .cut [0, 1, 2, 3],
    .cut [0, 1, 2, 3],
    .cut [0, 1, 2, 3],
    .keep (1000112132234354545, [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 5, 4, 5]) [5, 4, 3, 1, 2, 0],
    .keep (1010102122334354545, [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 5, 4, 5]) [5, 4, 3, 2, 1, 0],
    .keep (1000112122334354545, [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 5, 4, 5]) [5, 4, 3, 2, 1, 0],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1],
    .cut [0, 1]]
  decide +kernel
end Kemeny.Census
end SealPart10Source
noncomputable section AllProfilesSource
namespace Kemeny.Census
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
theorem all_profiles : ∀ d ∈ profiles, done d := by
  rw [list_profiles]
  simp only [List.forall_mem_cons]
  exact ⟨cover0, cover1, cover2, cover3, cover4, cover5, cover6, cover7, cover8, cover9, cover10,by simp⟩
end Kemeny.Census
end AllProfilesSource
noncomputable section FiberMatchSource
namespace Kemeny.Census
open Strand Doubling CoreCode
variable {I J : Type} [Fintype I] [Fintype J]
def pair (f : Dart I → ℕ) (i : I) :=
  (min (f (i,false)) (f (i,true)), max (f (i,false)) (f (i,true)))
theorem fiber_size (f : Dart I → ℕ) (x y : ℕ) :
    2 * Fintype.card {i // pair f i = (x,y)} =
      if x ≤ y then mult (pairedCore f) x y + (if x=y then 0 else mult (pairedCore f) y x) else 0 := by
  rw [Fintype.card_subtype,Finset.card_filter]
  by_cases h : x ≤ y
  · rw [ite_eq_left h]
    by_cases hx : x = y
    · subst y
      rw [ite_eq_left rfl,add_zero,mult,Fintype.sum_prod_type,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_bool]
      simp only [pair,Prod.mk.injEq]
      change 2 * (if _ then 1 else 0) =
        (if f (i,true)=x ∧ f (i,false)=x then 1 else 0) +
        (if f (i,false)=x ∧ f (i,true)=x then 1 else 0)
      split_ifs <;> omega
    rw [ite_eq_right hx,mult,mult,Fintype.sum_prod_type,Fintype.sum_prod_type,
        Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_bool,Fintype.sum_bool]
    let a := f (i,false)
    let b := f (i,true)
    change 2 * (if (min a b,max a b) = (x,y) then 1 else 0) =
      ((if b=x ∧ a=y then 1 else 0) + if a=x ∧ b=y then 1 else 0) +
      ((if b=y ∧ a=x then 1 else 0) + if a=y ∧ b=x then 1 else 0)
    simp only [Prod.mk.injEq]
    by_cases hab : a ≤ b
    · simp only [min_eq_left hab,max_eq_right hab];split_ifs <;> omega
    · have hba := le_of_not_ge hab
      simp only [min_eq_right hba,max_eq_left hba];split_ifs <;> omega
  · rw [ite_eq_right h]
    have ne (i : I) : pair f i ≠ (x,y) := by
      intro e
      simp only [pair,Prod.mk.injEq] at e
      omega
    simp [ne]
theorem matching {f : Dart I → ℕ} {g : Dart J → ℕ}
    (eq : ∀ x y, mult (pairedCore f) x y = mult (pairedCore g) x y) :
    ∃ σ : I ≃ J, ∀ i, pair f i = pair g (σ i) := by
  have cards (p : ℕ × ℕ) :
      Fintype.card {i // pair f i = p} = Fintype.card {j // pair g j = p} := by
    rcases p with ⟨x,y⟩
    have h := fiber_size f x y
    rw [eq,eq,← fiber_size g] at h
    omega
  let e := fun p => Fintype.equivOfCardEq (cards p)
  let σ := ((Equiv.sigmaFiberEquiv (pair f)).symm.trans
    (Equiv.sigmaCongrRight e)).trans (Equiv.sigmaFiberEquiv (pair g))
  exact ⟨σ,fun i => (e (pair f i) ⟨i,rfl⟩).prop.symm⟩
theorem aligned {f : Dart I → ℕ} {g : Dart J → ℕ}
    (eq : ∀ x y, mult (pairedCore f) x y = mult (pairedCore g) x y) :
    Nonempty (Iso (pairedCore f) (pairedCore g)) := by
  obtain ⟨σ,hσ⟩ := matching eq
  let flip := fun i => decide (f (i,false) ≠ g (σ i,false))
  let perm (i : I) : Bool ≃ Bool := if flip i then ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩ else Equiv.refl Bool
  let φ : Dart I ≃ Dart J := (Equiv.prodCongrRight perm).trans (Equiv.prodCongr σ (Equiv.refl _))
  have val (i : I) (b : Bool) : φ (i,b) = (σ i,if flip i then !b else b) := by
    simp only [φ,Equiv.trans_apply,Equiv.prodCongrRight_apply,Equiv.prodCongr_apply,
      perm]
    split <;> rfl
  have preserves (d : Dart I) : f d = g (φ d) := by
    rcases d with ⟨i,b⟩
    have h := hσ i
    simp only [pair,Prod.mk.injEq] at h
    rw [val]
    simp only [flip,decide_eq_true_eq]
    cases b <;> split <;> (try simp only [Bool.not_false,Bool.not_true]) <;> omega
  refine ⟨⟨φ,?_,?_⟩⟩
  · rintro ⟨i,b⟩
    change φ (i,!b) = ((φ (i,b)).1,!(φ (i,b)).2)
    rw [val,val]
    split <;> rfl
  · intro a b
    exact show f a = f b ↔ g (φ a) = g (φ b) from by rw [preserves a,preserves b]
end Kemeny.Census
end FiberMatchSource
noncomputable section GridIsoSource
namespace Kemeny.Census
open Four Bounds CoreCode Doubling Strand
variable {V W I J : Type} [DecidableEq V] [DecidableEq W] [Fintype I] [Fintype J]
  {f : Dart I → V} {g : Dart J → W} {l : List V} {s : List W}
def label (l : List V) (f : Dart I → V) := fun d => l.idxOf (f d)
def relabel (hf : ∀ d, f d ∈ l) : Iso (pairedCore f) (pairedCore (label l f)) where
  toDart := Equiv.refl _
  rev _ := rfl
  tails i j := (List.idxOf_inj (y:=f j) (hf i)).symm
omit [DecidableEq V] in
theorem entry_at (M : V → V → ℕ) (i j : ℕ) (hi : i < l.length) (hj : j < l.length) :
    entry (grid M l) i j = M l[i] l[j] := by
  simp only [entry,grid,List.getElem?_map,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj,Option.map_some,Option.getD_some]
theorem marked (hl : l.Nodup) (hf : ∀ d, f d ∈ l) (i j : ℕ) :
    mult (pairedCore (label l f)) i j = entry (grid (mult (pairedCore f)) l) i j := by
  have lt (d) : l.idxOf (f d) < l.length := List.idxOf_lt_length_iff.mpr (hf d)
  have test (d) (a) (ha : a < l.length) : l.idxOf (f d) = a ↔ f d = l[a] :=
    by
      have e := List.idxOf_inj (y:=l[a]) (hf d)
      rw [hl.idxOf_getElem a ha] at e
      exact e
  by_cases hi : i < l.length
  · by_cases hj : j < l.length
    · rw [entry_at _ _ _ hi hj,mult,mult]
      apply Finset.sum_congr rfl
      intro d _
      change (if l.idxOf (f d) = i ∧ l.idxOf (f ((pairedCore f).rev d)) = j then 1 else 0) =
        if f d = l[i] ∧ f ((pairedCore f).rev d) = l[j] then 1 else 0
      simp only [test _ _ hi,test _ _ hj]
    · have ne (d) : l.idxOf (f d) ≠ j := by have := lt d; omega
      simp only [entry,grid,List.getElem?_map,List.getElem?_eq_getElem hi,
        List.getElem?_eq_none (not_lt.mp hj),Option.map_some,Option.getD_some,
        Option.map_none,Option.getD_none]
      apply Finset.sum_eq_zero
      intro d _
      exact ite_eq_right (fun h => ne _ h.2)
  · have ne (d) : l.idxOf (f d) ≠ i := by have := lt d; omega
    simp only [entry,grid,List.getElem?_map,List.getElem?_eq_none (not_lt.mp hi),
      Option.map_none,Option.getD_none,List.getElem?_nil]
    apply Finset.sum_eq_zero
    intro d _
    exact ite_eq_right (fun h => ne _ h.1)
theorem of_grid (hl : l.Nodup) (hf : ∀ d, f d ∈ l) (hs : s.Nodup) (hg : ∀ d, g d ∈ s)
    (eq : grid (mult (pairedCore f)) l = grid (mult (pairedCore g)) s) :
    Nonempty (Iso (pairedCore f) (pairedCore g)) := by
  have h (i j) : mult (pairedCore (label l f)) i j = mult (pairedCore (label s g)) i j := by
    rw [marked hl hf,eq,marked hs hg]
  obtain ⟨φ⟩ := aligned h
  exact ⟨join (relabel hf) (join φ (invert (relabel hg)))⟩
theorem counts {r : Row} {w : Witness} (h : checkMatrix r w = true) :
    tally w.tails = mult (model r w) := by
  funext x y
  rw [tally,mult,sum_flat (sizes h).2.1]
  apply Finset.sum_congr rfl
  intro i _
  rw [← flip (r:=r) (w:=w)]
  rfl
end Kemeny.Census
end GridIsoSource
noncomputable section ReturnCodeSource
namespace Kemeny.ReturnCode
open Four Bounds Strand Doubling
variable {D V F W : Type} [Fintype D] [Fintype F] [DecidableEq V] [DecidableEq W]
def walks (G : DartGraph D V) : ℕ → D → D → ℕ
  | 0, a, b => if G.tail a = G.tail b then 1 else 0
  | n+1, a, b => ∑ i, if G.tail i = G.tail a then walks G n (G.rev i) b else 0
def score (G : DartGraph D V) : ℕ := ∑ i, (walks G 1 i i + walks G 4 i i)^2
theorem preserves {G : DartGraph D V} {H : DartGraph F W} (φ : Iso G H)
    (n : ℕ) (a b : D) : walks G n a b = walks H n (φ.toDart a) (φ.toDart b) := by
  induction n generalizing a with
  | zero => simp only [walks,φ.tails]
  | succ n ih =>
    rw [walks,walks]
    apply Fintype.sum_equiv φ.toDart
    intro i
    simp only [φ.tails,ih,φ.rev]
theorem invariant {G : DartGraph D V} {H : DartGraph F W} (φ : Iso G H) :
    score G = score H := by
  apply Fintype.sum_equiv φ.toDart
  intro i
  rw [preserves φ,preserves φ]
def count (l : List ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if a = b then 1 else 0
  | n+1, a, b => ((List.range l.length).map fun i =>
      if readAt l i = a then count l n (readAt l (Bounds.rev i)) b else 0).sum
def key (l : List ℕ) := ((List.range l.length).map fun i =>
  let v := readAt l i
  (count l 1 v v + count l 4 v v)^2).sum
variable {r : Row} {w : Witness} (h : q w = 2*r.b.length)
include h
theorem count_eq (n : ℕ) (a b : Dart (E r)) :
    count w.tails n (readAt w.tails (flat a)) (readAt w.tails (flat b)) =
      walks (model r w) n a b := by
  induction n generalizing a with
  | zero => rw [count,walks];rfl
  | succ n ih =>
    rw [count,walks,sum_flat h]
    apply Finset.sum_congr rfl
    intro i _
    rw [← flip (r:=r) (w:=w),ih]
    rfl
theorem score_eq : key w.tails = score (model r w) := by
  rw [key,score,sum_flat h]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [count_eq h,count_eq h]
end Kemeny.ReturnCode
end ReturnCodeSource
noncomputable section ReturnPart0Source
namespace Kemeny.ReturnCode
open Four
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem key000 : key [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 4, 5, 5] = 15234 := by decide +kernel
end Kemeny.ReturnCode
end ReturnPart0Source
noncomputable section ReturnPart1Source
namespace Kemeny.ReturnCode
open Four
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem key001 : key [0, 0, 0, 1, 1, 2, 1, 4, 2, 2, 3, 3, 3, 4, 4, 4] = 28194 := by decide +kernel
theorem key002 : key [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 4, 5, 5] = 17682 := by decide +kernel
theorem key003 : key [0, 0, 0, 2, 1, 1, 1, 3, 2, 2, 2, 3, 3, 3] = 51944 := by decide +kernel
theorem key004 : key [0, 0, 0, 4, 1, 1, 1, 4, 2, 2, 2, 4, 3, 3, 3, 4] = 17968 := by decide +kernel
theorem key005 : key [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 3, 3, 4, 4, 4] = 31594 := by decide +kernel
theorem key006 : key [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 5, 5, 5] = 20418 := by decide +kernel
theorem key007 : key [0, 0, 0, 3, 1, 1, 1, 3, 2, 2, 2, 3, 3, 3] = 67230 := by decide +kernel
theorem key008 : key [0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 4, 3, 3, 3, 4] = 24774 := by decide +kernel
theorem key009 : key [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 4, 5, 5] = 12402 := by decide +kernel
theorem key010 : key [0, 0, 0, 1, 1, 4, 1, 4, 2, 2, 2, 3, 3, 4, 3, 4] = 40236 := by decide +kernel
theorem key011 : key [0, 0, 0, 1, 1, 3, 1, 3, 2, 2, 2, 3, 3, 3] = 88310 := by decide +kernel
theorem key012 : key [0, 0, 0, 2, 1, 1, 1, 2, 2, 2, 2, 2] = 984576 := by decide +kernel
theorem key013 : key [0, 0, 0, 2, 1, 1, 1, 3, 2, 3, 2, 3, 2, 3] = 111752 := by decide +kernel
theorem key014 : key [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 5, 5, 5] = 10434 := by decide +kernel
theorem key015 : key [0, 0, 0, 1, 1, 2, 1, 4, 2, 4, 2, 4, 3, 3, 3, 4] = 20746 := by decide +kernel
theorem key016 : key [0, 0, 0, 3, 1, 1, 1, 3, 2, 3, 2, 3, 2, 3] = 122694 := by decide +kernel
theorem key017 : key [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 4, 3, 3, 4, 4] = 23446 := by decide +kernel
theorem key018 : key [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 5, 5, 5] = 17058 := by decide +kernel
theorem key019 : key [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 4, 4, 4] = 42988 := by decide +kernel
theorem key020 : key [0, 0, 0, 2, 1, 1, 1, 2, 2, 3, 2, 3, 3, 3] = 54576 := by decide +kernel
theorem key021 : key [0, 0, 0, 4, 1, 1, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4] = 17176 := by decide +kernel
theorem key022 : key [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 3, 3, 3] = 493406 := by decide +kernel
end Kemeny.ReturnCode
end ReturnPart1Source
noncomputable section ReturnPart2Source
namespace Kemeny.ReturnCode
open Four
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem key023 : key [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 3, 4, 3, 5, 4, 5, 4, 5] = 14466 := by decide +kernel
theorem key024 : key [0, 0, 0, 1, 1, 2, 1, 4, 2, 2, 3, 4, 3, 4, 3, 4] = 74478 := by decide +kernel
theorem key025 : key [0, 0, 0, 2, 1, 2, 1, 3, 1, 3, 2, 2, 3, 3] = 57116 := by decide +kernel
theorem key026 : key [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 4] = 45868 := by decide +kernel
theorem key027 : key [0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2] = 582708 := by decide +kernel
theorem key028 : key [0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 3, 3, 4, 4, 4] = 27426 := by decide +kernel
theorem key029 : key [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 3, 3, 3] = 502862 := by decide +kernel
theorem key030 : key [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 5, 4, 5] = 16914 := by decide +kernel
theorem key031 : key [0, 0, 0, 2, 1, 3, 1, 3, 1, 3, 2, 2, 2, 3] = 92164 := by decide +kernel
theorem key032 : key [0, 0, 0, 1, 1, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4] = 78838 := by decide +kernel
theorem key033 : key [0, 0, 0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 3] = 76390 := by decide +kernel
theorem key034 : key [0, 0, 0, 2, 1, 1, 1, 2, 1, 2, 2, 2] = 211296 := by decide +kernel
theorem key035 : key [0, 0, 0, 1, 1, 2, 1, 3, 2, 2, 2, 3, 3, 3] = 48782 := by decide +kernel
theorem key036 : key [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 4] = 22206 := by decide +kernel
theorem key037 : key [0, 0, 0, 2, 1, 2, 1, 2, 1, 3, 2, 3, 3, 3] = 43396 := by decide +kernel
theorem key038 : key [0, 0, 0, 1, 1, 4, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4] = 23934 := by decide +kernel
theorem key039 : key [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 3, 3, 4, 4, 4] = 25846 := by decide +kernel
theorem key040 : key [0, 0, 0, 3, 1, 2, 1, 2, 1, 3, 2, 3, 3, 3] = 66174 := by decide +kernel
theorem key041 : key [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5] = 14130 := by decide +kernel
theorem key042 : key [0, 0, 0, 4, 1, 2, 1, 2, 1, 3, 2, 4, 3, 4, 3, 4] = 32842 := by decide +kernel
theorem key043 : key [0, 0, 0, 1, 1, 2, 1, 2, 1, 2, 2, 2] = 316480 := by decide +kernel
theorem key044 : key [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 3, 3, 3] = 93734 := by decide +kernel
end Kemeny.ReturnCode
end ReturnPart2Source
noncomputable section ReturnPart3Source
namespace Kemeny.ReturnCode
open Four
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem key045 : key [0, 0, 0, 1, 1, 2, 1, 2, 2, 2, 2, 2] = 1366326 := by decide +kernel
theorem key046 : key [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 5, 3, 5, 4, 5] = 16890 := by decide +kernel
theorem key047 : key [0, 0, 0, 1, 1, 3, 1, 3, 2, 3, 2, 3, 2, 3] = 207062 := by decide +kernel
theorem key048 : key [0, 0, 0, 1, 1, 1, 1, 1, 1, 1] = 14519890 := by decide +kernel
theorem key049 : key [0, 0, 0, 1, 1, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4] = 20502 := by decide +kernel
theorem key050 : key [0, 0, 0, 2, 1, 2, 1, 3, 1, 3, 2, 3, 2, 3] = 47740 := by decide +kernel
theorem key051 : key [0, 0, 0, 2, 1, 2, 1, 2, 1, 2, 2, 2] = 430740 := by decide +kernel
theorem key052 : key [0, 0, 0, 1, 1, 2, 1, 3, 2, 3, 2, 3, 2, 3] = 104718 := by decide +kernel
theorem key053 : key [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5] = 9402 := by decide +kernel
theorem key054 : key [0, 0, 0, 4, 1, 2, 1, 3, 1, 4, 2, 3, 2, 4, 3, 4] = 11920 := by decide +kernel
theorem key055 : key [0, 0, 0, 1, 1, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 4] = 46996 := by decide +kernel
theorem key056 : key [0, 0, 0, 3, 1, 2, 1, 3, 1, 3, 2, 3, 2, 3] = 62214 := by decide +kernel
theorem key057 : key [0, 0, 0, 2, 1, 2, 1, 2, 1, 2, 1, 2] = 731808 := by decide +kernel
theorem key058 : key [0, 1, 0, 2, 0, 2, 1, 3, 1, 3, 2, 2, 3, 3] = 71318 := by decide +kernel
theorem key059 : key [0, 1, 0, 1, 0, 2, 1, 1, 2, 2, 2, 2] = 529176 := by decide +kernel
theorem key060 : key [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 4, 3, 4, 4, 4] = 42220 := by decide +kernel
theorem key061 : key [0, 0, 0, 1, 0, 2, 1, 1, 1, 2, 2, 2] = 92928 := by decide +kernel
theorem key062 : key [0, 2, 0, 2, 0, 2, 1, 2, 1, 3, 1, 3, 3, 3] = 104648 := by decide +kernel
theorem key063 : key [0, 0, 0, 1, 0, 1, 1, 2, 1, 2, 2, 2] = 113696 := by decide +kernel
theorem key064 : key [0, 0, 0, 0, 0, 1, 1, 1, 1, 1] = 1274490 := by decide +kernel
theorem key065 : key [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 3, 3, 3] = 492638 := by decide +kernel
theorem key066 : key [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 3, 4, 3, 5, 4, 5, 4, 5] = 13698 := by decide +kernel
end Kemeny.ReturnCode
end ReturnPart3Source
noncomputable section ReturnPart4Source
namespace Kemeny.ReturnCode
open Four
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem key067 : key [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 2, 3, 3] = 34566 := by decide +kernel
theorem key068 : key [0, 1, 0, 1, 0, 2, 1, 3, 2, 2, 2, 3, 3, 3] = 44576 := by decide +kernel
theorem key069 : key [0, 1, 0, 1, 0, 1, 1, 2, 2, 2, 2, 2] = 583744 := by decide +kernel
theorem key070 : key [0, 1, 0, 1, 0, 2, 1, 2, 2, 4, 3, 4, 3, 4, 3, 4] = 73710 := by decide +kernel
theorem key071 : key [0, 1, 0, 1, 0, 2, 1, 2, 2, 3, 2, 3, 3, 3] = 53736 := by decide +kernel
theorem key072 : key [0, 2, 0, 2, 0, 2, 1, 3, 1, 3, 1, 3, 2, 3] = 143648 := by decide +kernel
theorem key073 : key [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 4] = 25510 := by decide +kernel
theorem key074 : key [0, 1, 0, 1, 0, 2, 1, 4, 2, 3, 2, 3, 3, 4, 4, 4] = 25134 := by decide +kernel
theorem key075 : key [0, 0, 0, 1, 0, 1, 1, 1, 1, 1] = 1978224 := by decide +kernel
theorem key076 : key [0, 1, 0, 2, 0, 2, 1, 1, 1, 2, 2, 2] = 149148 := by decide +kernel
theorem key077 : key [0, 1, 0, 1, 0, 4, 1, 4, 2, 3, 2, 3, 2, 4, 3, 4] = 16384 := by decide +kernel
theorem key078 : key [0, 2, 0, 2, 0, 2, 1, 1, 1, 2, 1, 2] = 267888 := by decide +kernel
theorem key079 : key [0, 1, 0, 2, 0, 2, 1, 2, 1, 3, 2, 3, 3, 3] = 36446 := by decide +kernel
theorem key080 : key [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 4, 3, 5, 4, 5, 4, 5] = 19074 := by decide +kernel
theorem key081 : key [0, 0, 0, 1, 0, 2, 1, 2, 1, 2, 1, 2] = 157984 := by decide +kernel
theorem key082 : key [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 4, 3, 4, 4, 4] = 17286 := by decide +kernel
theorem key083 : key [0, 2, 0, 2, 0, 3, 1, 2, 1, 2, 1, 3, 3, 3] = 58472 := by decide +kernel
theorem key084 : key [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 4, 3, 5, 3, 5, 4, 5] = 19602 := by decide +kernel
theorem key085 : key [0, 1, 0, 1, 0, 2, 1, 2, 2, 2, 2, 2] = 983064 := by decide +kernel
theorem key086 : key [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 3, 3, 3] = 91670 := by decide +kernel
theorem key087 : key [0, 1, 0, 1, 0, 3, 1, 3, 2, 3, 2, 3, 2, 3] = 121734 := by decide +kernel
theorem key088 : key [0, 0, 0, 1, 0, 1, 0, 1, 1, 1] = 992250 := by decide +kernel
end Kemeny.ReturnCode
end ReturnPart4Source
noncomputable section ReturnPart5Source
namespace Kemeny.ReturnCode
open Four
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem key089 : key [0, 1, 0, 1, 0, 2, 1, 4, 2, 3, 2, 4, 3, 4, 3, 4] = 23710 := by decide +kernel
theorem key090 : key [0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 3, 2, 3] = 140000 := by decide +kernel
theorem key091 : key [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 5, 3, 4, 3, 5, 4, 5] = 9666 := by decide +kernel
theorem key092 : key [0, 1, 0, 1, 0, 2, 1, 3, 2, 4, 2, 4, 3, 4, 3, 4] = 39420 := by decide +kernel
theorem key093 : key [0, 1, 0, 1, 0, 2, 1, 2, 1, 2, 2, 2] = 176064 := by decide +kernel
theorem key094 : key [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 3, 3, 3] = 58806 := by decide +kernel
theorem key095 : key [0, 2, 0, 2, 0, 3, 1, 2, 1, 3, 1, 3, 2, 3] = 38688 := by decide +kernel
theorem key096 : key [0, 1, 0, 2, 0, 2, 1, 3, 1, 3, 2, 3, 2, 3] = 102326 := by decide +kernel
theorem key097 : key [0, 0, 0, 0, 0, 0, 0, 0] = 134742528 := by decide +kernel
theorem key098 : key [0, 1, 0, 2, 0, 3, 1, 2, 1, 4, 2, 4, 3, 4, 3, 4] = 22854 := by decide +kernel
theorem key099 : key [0, 1, 0, 1, 0, 1, 1, 1, 1, 1] = 4334578 := by decide +kernel
theorem key100 : key [0, 1, 0, 2, 0, 2, 1, 2, 1, 2, 2, 2] = 320718 := by decide +kernel
theorem key101 : key [0, 1, 0, 1, 0, 1, 0, 1, 1, 1] = 1712536 := by decide +kernel
theorem key102 : key [0, 2, 0, 2, 0, 2, 1, 2, 1, 2, 1, 2] = 787320 := by decide +kernel
theorem key103 : key [0, 1, 0, 2, 0, 3, 1, 2, 1, 4, 2, 5, 3, 4, 3, 5, 4, 5] = 6498 := by decide +kernel
theorem key104 : key [0, 1, 0, 2, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3] = 70422 := by decide +kernel
theorem key105 : key [0, 1, 0, 2, 0, 2, 1, 2, 1, 2, 1, 2] = 258720 := by decide +kernel
theorem key106 : key [0, 1, 0, 1, 0, 1, 0, 1, 0, 1] = 3906250 := by decide +kernel
theorem key107 : key [0, 1, 0, 1, 0, 2, 0, 2, 1, 2, 1, 2] = 110592 := by decide +kernel
theorem key108 : key [0, 1, 0, 2, 0, 3, 1, 2, 1, 3, 2, 3, 2, 3] = 32678 := by decide +kernel
theorem key109 : key [0, 1, 0, 2, 0, 4, 1, 3, 1, 4, 2, 3, 2, 4, 3, 4] = 11008 := by decide +kernel
theorem key110 : key [0, 1, 0, 2, 0, 3, 1, 4, 1, 5, 2, 4, 2, 5, 3, 4, 3, 5] = 13122 := by decide +kernel
end Kemeny.ReturnCode
end ReturnPart5Source
noncomputable section ReturnTableSource
namespace Kemeny.ReturnCode
open Four
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def keys : List ℕ := [15234, 28194, 17682, 51944, 17968, 31594, 20418, 67230, 24774, 12402, 40236, 88310, 984576, 111752, 10434, 20746, 122694, 23446, 17058, 42988, 54576, 17176, 493406, 14466, 74478, 57116, 45868, 582708, 27426, 502862, 16914, 92164, 78838, 76390, 211296, 48782, 22206, 43396, 23934, 25846, 66174, 14130, 32842, 316480, 93734, 1366326, 16890, 207062, 14519890, 20502, 47740, 430740, 104718, 9402, 11920, 46996, 62214, 731808, 71318, 529176, 42220, 92928, 104648, 113696, 1274490, 492638, 13698, 34566, 44576, 583744, 73710, 53736, 143648, 25510, 25134, 1978224, 149148, 16384, 267888, 36446, 19074, 157984, 17286, 58472, 19602, 983064, 91670, 121734, 992250, 23710, 140000, 9666, 39420, 176064, 58806, 38688, 102326, 134742528, 22854, 4334578, 320718, 1712536, 787320, 6498, 70422, 258720, 3906250, 110592, 32678, 11008, 13122]
theorem all_keys : ids.map (fun p => key p.2) = keys := by
  unfold ids keys
  refine congrArg₂ List.cons key000 ?_
  refine congrArg₂ List.cons key001 ?_
  refine congrArg₂ List.cons key002 ?_
  refine congrArg₂ List.cons key003 ?_
  refine congrArg₂ List.cons key004 ?_
  refine congrArg₂ List.cons key005 ?_
  refine congrArg₂ List.cons key006 ?_
  refine congrArg₂ List.cons key007 ?_
  refine congrArg₂ List.cons key008 ?_
  refine congrArg₂ List.cons key009 ?_
  refine congrArg₂ List.cons key010 ?_
  refine congrArg₂ List.cons key011 ?_
  refine congrArg₂ List.cons key012 ?_
  refine congrArg₂ List.cons key013 ?_
  refine congrArg₂ List.cons key014 ?_
  refine congrArg₂ List.cons key015 ?_
  refine congrArg₂ List.cons key016 ?_
  refine congrArg₂ List.cons key017 ?_
  refine congrArg₂ List.cons key018 ?_
  refine congrArg₂ List.cons key019 ?_
  refine congrArg₂ List.cons key020 ?_
  refine congrArg₂ List.cons key021 ?_
  refine congrArg₂ List.cons key022 ?_
  refine congrArg₂ List.cons key023 ?_
  refine congrArg₂ List.cons key024 ?_
  refine congrArg₂ List.cons key025 ?_
  refine congrArg₂ List.cons key026 ?_
  refine congrArg₂ List.cons key027 ?_
  refine congrArg₂ List.cons key028 ?_
  refine congrArg₂ List.cons key029 ?_
  refine congrArg₂ List.cons key030 ?_
  refine congrArg₂ List.cons key031 ?_
  refine congrArg₂ List.cons key032 ?_
  refine congrArg₂ List.cons key033 ?_
  refine congrArg₂ List.cons key034 ?_
  refine congrArg₂ List.cons key035 ?_
  refine congrArg₂ List.cons key036 ?_
  refine congrArg₂ List.cons key037 ?_
  refine congrArg₂ List.cons key038 ?_
  refine congrArg₂ List.cons key039 ?_
  refine congrArg₂ List.cons key040 ?_
  refine congrArg₂ List.cons key041 ?_
  refine congrArg₂ List.cons key042 ?_
  refine congrArg₂ List.cons key043 ?_
  refine congrArg₂ List.cons key044 ?_
  refine congrArg₂ List.cons key045 ?_
  refine congrArg₂ List.cons key046 ?_
  refine congrArg₂ List.cons key047 ?_
  refine congrArg₂ List.cons key048 ?_
  refine congrArg₂ List.cons key049 ?_
  refine congrArg₂ List.cons key050 ?_
  refine congrArg₂ List.cons key051 ?_
  refine congrArg₂ List.cons key052 ?_
  refine congrArg₂ List.cons key053 ?_
  refine congrArg₂ List.cons key054 ?_
  refine congrArg₂ List.cons key055 ?_
  refine congrArg₂ List.cons key056 ?_
  refine congrArg₂ List.cons key057 ?_
  refine congrArg₂ List.cons key058 ?_
  refine congrArg₂ List.cons key059 ?_
  refine congrArg₂ List.cons key060 ?_
  refine congrArg₂ List.cons key061 ?_
  refine congrArg₂ List.cons key062 ?_
  refine congrArg₂ List.cons key063 ?_
  refine congrArg₂ List.cons key064 ?_
  refine congrArg₂ List.cons key065 ?_
  refine congrArg₂ List.cons key066 ?_
  refine congrArg₂ List.cons key067 ?_
  refine congrArg₂ List.cons key068 ?_
  refine congrArg₂ List.cons key069 ?_
  refine congrArg₂ List.cons key070 ?_
  refine congrArg₂ List.cons key071 ?_
  refine congrArg₂ List.cons key072 ?_
  refine congrArg₂ List.cons key073 ?_
  refine congrArg₂ List.cons key074 ?_
  refine congrArg₂ List.cons key075 ?_
  refine congrArg₂ List.cons key076 ?_
  refine congrArg₂ List.cons key077 ?_
  refine congrArg₂ List.cons key078 ?_
  refine congrArg₂ List.cons key079 ?_
  refine congrArg₂ List.cons key080 ?_
  refine congrArg₂ List.cons key081 ?_
  refine congrArg₂ List.cons key082 ?_
  refine congrArg₂ List.cons key083 ?_
  refine congrArg₂ List.cons key084 ?_
  refine congrArg₂ List.cons key085 ?_
  refine congrArg₂ List.cons key086 ?_
  refine congrArg₂ List.cons key087 ?_
  refine congrArg₂ List.cons key088 ?_
  refine congrArg₂ List.cons key089 ?_
  refine congrArg₂ List.cons key090 ?_
  refine congrArg₂ List.cons key091 ?_
  refine congrArg₂ List.cons key092 ?_
  refine congrArg₂ List.cons key093 ?_
  refine congrArg₂ List.cons key094 ?_
  refine congrArg₂ List.cons key095 ?_
  refine congrArg₂ List.cons key096 ?_
  refine congrArg₂ List.cons key097 ?_
  refine congrArg₂ List.cons key098 ?_
  refine congrArg₂ List.cons key099 ?_
  refine congrArg₂ List.cons key100 ?_
  refine congrArg₂ List.cons key101 ?_
  refine congrArg₂ List.cons key102 ?_
  refine congrArg₂ List.cons key103 ?_
  refine congrArg₂ List.cons key104 ?_
  refine congrArg₂ List.cons key105 ?_
  refine congrArg₂ List.cons key106 ?_
  refine congrArg₂ List.cons key107 ?_
  refine congrArg₂ List.cons key108 ?_
  refine congrArg₂ List.cons key109 ?_
  refine congrArg₂ List.cons key110 ?_
  rfl
end Kemeny.ReturnCode
end ReturnTableSource
noncomputable section DistinctRowsSource
namespace Kemeny.ReturnCode
open Bounds Four Strand
set_option maxRecDepth 4096
set_option maxHeartbeats 24000000
theorem distinct : (ids.map (fun p => key p.2)).Nodup := by
  rw [all_keys]
  decide +kernel
theorem separate {a b : ℕ × List ℕ} (ha : a ∈ ids) (hb : b ∈ ids)
    {r s : Row} {u v : Witness} (hu : checkMatrix r u = true) (hv : checkMatrix s v = true)
    (au : u.tails = a.2) (bv : v.tails = b.2) (φ : Iso (model r u) (model s v)) : a = b := by
  apply List.inj_on_of_nodup_map distinct ha hb
  rw [← au,← bv,score_eq (sizes hu).2.1,score_eq (sizes hv).2.1,invariant φ]
theorem distribution : (List.range 6).map (fun i =>
    (ids.filter fun p => p.2.length == 2*(i+4)).length) = [1,7,20,36,30,17] := by
  decide +kernel
end Kemeny.ReturnCode
end DistinctRowsSource
noncomputable section RowCodeSource
namespace Kemeny.ReturnCode
open Four Bounds Strand CoreCode Doubling
variable {D V F W : Type} [Fintype D] [Fintype F]
  [DecidableEq V] [DecidableEq W]
theorem sizes_of_iso {G : DartGraph D V} {H : DartGraph F W} (φ : Iso G H) :
    (Finset.univ.image G.tail).card = (Finset.univ.image H.tail).card := by
  classical
  let f (v) (hv : v ∈ Finset.univ.image G.tail) := (Finset.mem_image.mp hv).choose
  have eq (v) (hv : v ∈ Finset.univ.image G.tail) :
      G.tail (f v hv) = v := (Finset.mem_image.mp hv).choose_spec.2
  apply Finset.card_bij (fun v h => H.tail (φ.toDart (f v h)))
  · exact fun _ _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro v h u k e
    have := (φ.tails _ _).mpr e
    rwa [eq v h,eq u k] at this
  · intro u hu
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨i,rfl⟩ := φ.toDart.surjective d
    exact ⟨G.tail i,Finset.mem_image_of_mem _ (Finset.mem_univ _),(φ.tails _ _).mp (eq _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩
theorem vertex_image {G : DartGraph D V} [Fintype V] (hd : G.MinThree) :
    vertices G = Finset.univ.image G.tail := by
  ext v
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := vertex_dart h
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd i⟩
theorem profile_sizes : ∀ d ∈ ids,
    d.2.toFinset.card + 4 = d.2.length/2 + 1 ∧ d.2.length ≤ 18 := by decide +kernel
variable {r : Row} {w : Witness} (hw : checkMatrix r w = true)
include hw
theorem vertices_eq : Finset.univ.image (model r w).tail = w.tails.toFinset := by
  have e := (sizes hw).2.1
  ext v
  rw [Finset.mem_image,List.mem_toFinset]
  constructor
  · rintro ⟨i,_,rfl⟩
    have hi : flat i < w.tails.length := flat_lt e i
    change readAt w.tails (flat i) ∈ w.tails
    rw [readAt,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem hi
  · intro h
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp h
    obtain ⟨d,rfl⟩ := flat_onto e j hj
    refine ⟨d,Finset.mem_univ _,?_⟩
    change readAt w.tails (flat d) = _
    rw [readAt,List.getElem?_eq_getElem hj,Option.getD_some]
theorem toCode {d : ℕ × List ℕ} (hd : d ∈ ids) (ht : w.tails = d.2) :
    ∃ c : Code 4, Nonempty (Iso (model r w) (gr c)) := by
  obtain ⟨hv,hm⟩ := profile_sizes _ hd
  rw [← ht] at hv hm
  obtain ⟨_,he,hp⟩ := sizes hw
  unfold q at he hp
  let σ := Equiv.refl (E r)
  let a : Raw 4 := ⟨⟨r.b.length,by omega⟩,labels (model r w) σ⟩
  let φ : Iso (model r w) (base a) := encodeIso _ σ (fun _ => rfl)
  have deg := iso_min φ (min_three hw)
  have ok : valid a := by
    refine ⟨show 0 < r.b.length by omega,deg,iso_connected φ (Four.connected hw),?_⟩
    rw [vertex_image deg,← sizes_of_iso φ,vertices_eq hw]
    change _ = r.b.length + 1
    omega
  exact ⟨⟨a,ok⟩,⟨φ⟩⟩
abbrev Index := ↥(ids.toFinset)
def Represents (i : Index) (c : Code 4) : Prop :=
  ∃ (r : Row) (w : Witness), checkMatrix r w = true ∧ w.tails = i.val.2 ∧
    Nonempty (Iso (model r w) (gr c))
omit hw in
theorem represents_unique {i j : Index} {c d : Code 4} (hc : Represents i c)
    (hd : Represents j d) (φ : Iso (gr c) (gr d)) : i = j := by
  obtain ⟨_,_,hu,ht,⟨ψ⟩⟩ := hc
  obtain ⟨_,_,hv,hs,⟨ξ⟩⟩ := hd
  exact Subtype.ext (separate (List.mem_toFinset.mp i.prop) (List.mem_toFinset.mp j.prop)
    hu hv ht hs (join ψ (join φ (invert ξ))))
omit hw in
theorem family : Fintype.card Index = 111 ∧ ∃ f : Index → Code 4, (∀ i, Represents i (f i)) ∧
    ∀ i j, i ≠ j → ¬ Nonempty (Iso (gr (f i)) (gr (f j))) := by
  constructor
  · rw [Fintype.card_coe,List.toFinset_card_of_nodup (List.Nodup.of_map _ recordCount.2.1)]
    exact recordCount.1
  have ex (i : Index) : ∃ c, Represents i c := by
    have hi := List.mem_toFinset.mp i.prop
    obtain ⟨r,w,_,ht,_,hu,_⟩ := checked _ hi
    obtain ⟨c,hc⟩ := toCode hu hi ht
    exact ⟨c,r,w,hu,ht,hc⟩
  choose f hf using ex
  exact ⟨f,hf,fun i j ne ⟨φ⟩ => ne (represents_unique (hf i) (hf j) φ)⟩
end Kemeny.ReturnCode
end RowCodeSource
noncomputable section ExhaustSource
namespace Kemeny.Census
open Four Bounds Strand Doubling CoreCode ReturnCode
theorem no_cut (c : Code 4) {l : List (Finset (Dart (Ed c)))} (hl : l.Nodup)
    (h : ∀ v, v ∈ l ↔ v ∈ vertices (gr c)) (s : List ℕ) :
    approve (grid (mult (gr c)) l) (.cut s) ≠ true := by
  intro he
  let G := gr c
  have ht (d) : G.tail d ∈ l := (h _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,c.prop.2.1 d⟩)
  have len : (grid (mult (gr c)) l).length = l.length := List.length_map _
  simp only [approve,len,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,List.mem_range] at he
  obtain ⟨⟨⟨i,hi,hs⟩,⟨j,hj,hn⟩⟩,eq⟩ := he
  obtain ⟨a,ha⟩ := vertex_dart ((h _).mp (List.getElem_mem hi))
  obtain ⟨b,hb⟩ := vertex_dart ((h _).mp (List.getElem_mem hj))
  have propagate (v) (hv : Relation.ReflTransGen
      (fun v w => ∃ k, G.tail k = v ∧ G.tail (G.rev k) = w) (G.tail a) v) :
      l.idxOf v ∈ s := by
    induction hv with
    | refl =>
      change l.idxOf ((gr c).tail a) ∈ s
      rw [ha,hl.idxOf_getElem i hi]
      exact hs
    | tail _ edge ih =>
      obtain ⟨k,rfl,rfl⟩ := edge
      have hk := List.idxOf_lt_length_iff.mpr (ht k)
      have hk' := List.idxOf_lt_length_iff.mpr (ht (G.rev k))
      rcases eq _ hk _ hk' with (z|z)|z
      · exact (z ih).elim
      · exact z
      rw [entry_at _ _ _ hk hk',List.getElem_idxOf hk,List.getElem_idxOf hk'] at z
      exact ((pos_of_dart G k).ne' z).elim
  have hh := propagate _ (c.prop.2.2.1 a b)
  change l.idxOf ((gr c).tail b) ∈ s at hh
  rw [hb,hl.idxOf_getElem j hj] at hh
  exact hn hh
theorem cover (c : Code 4) : ∃ d ∈ ids, ∀ (r : Row) (w : Witness),
    checkMatrix r w = true → w.tails = d.2 → Nonempty (Iso (gr c) (model r w)) := by
  obtain ⟨d,hd,l,hl,h,hm⟩ := generated c
  obtain ⟨s,hs⟩ := all_profiles d hd _ hm
  cases s with
  | cut t => exact (no_cut c hl h t hs).elim
  | keep k p =>
    simp only [approve,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at hs
    obtain ⟨⟨⟨⟨hk,hp⟩,ht⟩,_⟩,eq⟩ := hs
    refine ⟨k,hk,?_⟩
    intro r w hw he
    have hg (i) : (model r w).tail i ∈ p := by
      apply ht
      rw [← he,← List.mem_toFinset,← vertices_eq hw]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [← he,counts hw] at eq
    exact of_grid (f:=c.val.2) (g:=(model r w).tail) hl
      (fun i => (h _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,c.prop.2.1 i⟩))
      hp hg eq.symm
theorem exactly_one (c : Code 4) : ∃! i : Index, Represents i c := by
  obtain ⟨d,hd,h⟩ := cover c
  obtain ⟨r,w,_,ht,_,hw,_⟩ := checked d hd
  obtain ⟨φ⟩ := h r w hw ht
  let i : Index := ⟨d,List.mem_toFinset.mpr hd⟩
  have hi : Represents i c := ⟨r,w,hw,ht,⟨invert φ⟩⟩
  exact ⟨i,hi,fun j hj => represents_unique hj hi
    ⟨Equiv.refl _,fun _ => rfl,fun _ _ => Iff.rfl⟩⟩
theorem same_model {r s : Row} {u v : Witness} (hu : checkMatrix r u = true)
    (hv : checkMatrix s v = true) (ht : u.tails = v.tails) :
    Nonempty (Iso (model r u) (model s v)) := by
  have he := (sizes hu).2.1
  have hf := (sizes hv).2.1
  unfold q at he hf
  rw [ht] at he
  have hn : r.b.length = s.b.length := by omega
  let σ : E r ≃ E s := finCongr hn
  refine ⟨⟨Equiv.prodCongr σ (Equiv.refl _),fun _ => rfl,?_⟩⟩
  intro i j
  change readAt u.tails (flat i) = readAt u.tails (flat j) ↔ _
  rw [ht]
  exact Iff.rfl
theorem census : ∃ f : Index → Code 4, Fintype.card Index = 111 ∧
    (∀ i, Represents i (f i)) ∧ ∀ c : Code 4, ∃! i, Nonempty (Iso (gr c) (gr (f i))) := by
  obtain ⟨hc,f,hf,_⟩ := family
  refine ⟨f,hc,hf,?_⟩
  intro c
  obtain ⟨i,hi,_⟩ := exactly_one c
  refine ⟨i,?_,fun j ⟨φ⟩ => represents_unique (hf j) hi (invert φ)⟩
  obtain ⟨_,_,hu,ht,⟨ψ⟩⟩ := hi
  obtain ⟨_,_,hv,hs,⟨ξ⟩⟩ := hf i
  obtain ⟨φ⟩ := same_model hu hv (ht.trans hs.symm)
  exact ⟨join (invert ψ) (join φ ξ)⟩
end Kemeny.Census
end ExhaustSource
noncomputable section TotalRowsSource
namespace Kemeny.Roster
open Four Bounds CoreCode Strand
theorem from_code (c : Code 4) :
    ∃ r w, Included r w ∧ Nonempty (Iso (model r w) (gr c)) := by
  obtain ⟨d,hd,hc⟩ := Census.cover c
  rw [← projects] at hd
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
  obtain ⟨r,w,h,rfl⟩ := select a ha
  obtain ⟨φ⟩ := hc r w h.2.2.2.1 rfl
  exact ⟨r,w,h,⟨invert φ⟩⟩
theorem to_code {r : Row} {w : Witness} (h : Included r w) :
    ∃ c : Code 4, Nonempty (Iso (model r w) (gr c)) := by
  have hm : (r.tag,w.tails) ∈ ids := by
    rw [← projects]
    exact List.mem_map.mpr ⟨_,h.1,rfl⟩
  exact ReturnCode.toCode h.2.2.2.1 hm rfl
theorem different {r s : Row} {u v : Witness} (hu : Included r u) (hv : Included s v)
    (φ : Iso (model r u) (model s v)) : r.tag = s.tag := by
  have hm : (r.tag,u.tails) ∈ ids := by
    rw [← projects]
    exact List.mem_map.mpr ⟨_,hu.1,rfl⟩
  have hn : (s.tag,v.tails) ∈ ids := by
    rw [← projects]
    exact List.mem_map.mpr ⟨_,hv.1,rfl⟩
  exact congrArg Prod.fst (ReturnCode.separate hm hn hu.2.2.2.1 hv.2.2.2.1 rfl rfl φ)
end Kemeny.Roster
end TotalRowsSource
noncomputable section RowTransferSource
namespace Kemeny.Roster
open Four Bounds Strand GraphK CoreCode RowBounds Offsets
variable {m : ℕ} {D V : Type} [Fintype D] [DecidableEq D] [DecidableEq V]
  {G : DartGraph D V}
theorem represent [Fintype V] (hd : MinTwo G) (hc : G.Connected) (hs : Simple G)
    (hm : Fintype.card D = 2*m) (hn : m+1 = Fintype.card V+4) :
    ∃ r w, Included r w ∧ ∃ φ : Iso (model r w) (core hd),
      admissible (B r) m (lengths φ) ∧
      ∀ i, Catalog.num G m i = RowGraph.value r w (lengths φ) := by
  obtain ⟨c,⟨ψ⟩⟩ := CoreCode.covers (r:=4) (by decide) hm hn hd hc
  obtain ⟨r,w,h,⟨ρ⟩⟩ := from_code c
  have hw := h.2.2.2.1
  obtain ⟨φ,hφ⟩ := RowGraph.normalize hw (join ρ ψ) hs hc hm
  exact ⟨r,w,h,φ,hφ,RowGraph.compute hw hc φ hφ⟩
theorem realize {r : Row} {w : Witness} (h : Included r w) {l : E r → ℤ}
    (hl : admissible (B r) m l) :
    ∃ (D V : Type) (_f : Fintype D) (_v : Fintype V) (_d : DecidableEq D) (_u : DecidableEq V)
      (G : DartGraph D V) (hd : MinTwo G) (ψ : Iso (model r w) (core hd)),
      G.Connected ∧ Simple G ∧ Fintype.card D = 2*m ∧ m+1 = Fintype.card V + 4 ∧
      lengths ψ = l ∧ (∀ i, Catalog.num G m i = RowGraph.value r w l) := by
  obtain ⟨_,⟨ρ⟩⟩ := to_code h
  exact RowGraph.expand h.2.2.2.1 ρ _ hl
end Kemeny.Roster
end RowTransferSource
noncomputable section Sharp4Source
namespace Kemeny.Short
open Bounds Four RowBounds RowGraph Roster Offsets GraphK Strand
def Exact (m : ℕ) (cmp : ℝ → ℝ → Prop) (q : ℝ) :=
  ∃ (D V : Type) (_f : Fintype D) (_v : Fintype V) (_d : DecidableEq D) (_u : DecidableEq V)
    (G : DartGraph D V), MinTwo G ∧ G.Connected ∧ Simple G ∧ Fintype.card D = 2*m ∧
    m+1 = Fintype.card V + 4 ∧ (∀ i, Catalog.num G m i = q) ∧
    ∀ (F W : Type) [Fintype F] [Fintype W] [DecidableEq F] [DecidableEq W]
      (H : DartGraph F W), MinTwo H → H.Connected → Simple H → Fintype.card F = 2*m →
       m+1 = Fintype.card W + 4 → ∀ j, cmp (Catalog.num H m j) q ∧
         (Catalog.num H m j = q → Nonempty (Iso H G))
variable {m num den tag : ℕ}
theorem transfer {q : ℝ} {cmp : ℝ → ℝ → Prop}
    (att : ∃ r u l, Included r u ∧ admissible (B r) m l ∧ RowGraph.value r u l = q)
    (test : ∀ r u l, Included r u → admissible (B r) m l → cmp (RowGraph.value r u l) q)
    (uniq : ∀ r u s v l k, Included r u → Included s v →
      admissible (B r) m l → admissible (B s) m k →
      RowGraph.value r u l = q → RowGraph.value s v k = q → RowIso.Same r u s v l k) :
    Exact m cmp q := by
  obtain ⟨s,v,k,hv,hk,ek⟩ := att
  obtain ⟨D,V,fd,fv,dd,dv,G,hd,ψ,hc,hs,hm,hn,ep,eg⟩ := realize hv hk
  refine ⟨D,V,fd,fv,dd,dv,G,hd,hc,hs,hm,hn,fun i => (eg i).trans ek,?_⟩
  intro F W _ _ _ _ H he hh hS hM hN j
  obtain ⟨r,u,hu,φ,hl,eh⟩ := represent he hh hS hM hN
  rw [eh j]
  refine ⟨test _ _ _ hu hl,fun eq => ?_⟩
  let _ := RowGraph.nonempty hu.2.2.2.1
  apply (RowIso.classes φ ψ hh hc (Classical.arbitrary _)).mpr
  rw [ep]
  exact uniq _ _ _ _ _ _ hu hv hl hk eq ek
theorem maximum {xs : List (List ℕ)} (e : (m,num,den,tag,xs) ∈ maxima) :
    Exact m (· ≤ ·) ((num:ℝ)/den) := by
  have hd : (0:ℝ) < den := by exact_mod_cast (max_info e).1
  apply transfer
  · obtain ⟨r,u,l,h,hl,he⟩ := max_attained e
    exact ⟨r,u,l,h,hl,(eq_div_iff hd.ne').mpr ((mul_comm _ _).trans he)⟩
  · intro r u l h hl
    exact (le_div_iff₀ hd).mpr (by rw [mul_comm];exact (max_bound e h hl).1)
  · intro r u s v l k hu hv hl hk el ek
    apply max_class e hu hv hl hk
    · rw [mul_comm];exact (eq_div_iff hd.ne').mp el
    · rw [mul_comm];exact (eq_div_iff hd.ne').mp ek
theorem minimum {ix : List ℕ} (e : (m,num,den,tag,ix) ∈ minima) :
    Exact m (· ≥ ·) ((num:ℝ)/den) :=
  transfer (min_attained e) (fun _ _ _ h hl => (min_bound e h hl).1)
    (fun _ _ _ _ _ _ => min_class e)
theorem minimum_tail (hm : 18 ≤ m) : Exact m (· ≥ ·) (tailScore m) :=
  transfer (tail_attained hm) (fun _ _ _ h hl => (tail_bound hm h hl).1)
    (fun _ _ _ _ _ _ => tail_class hm)
end Kemeny.Short
end Sharp4Source
