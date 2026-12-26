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
namespace Kemeny.Switch
/-- Star rounding loss at the residue modulo four. -/
def lossS (m : ℕ) : ℚ :=
  let k : ℚ := (m % 4 : ℕ)
  k * (4 - k) / 2
/-- Path rounding loss at the parity of the available length. -/
def lossP (m : ℕ) : ℚ := 3 / 2 * ((m - 9) % 2 : ℕ)
/-- Smaller cost at two consecutive integers. -/
def localF (j f : ℕ) : ℚ :=
  min (9 / 2 * ((j : ℚ) / 27) ^ 2 + 5 / 6 * (f % 2 : ℕ))
      (9 / 2 * (1 - (j : ℚ) / 27) ^ 2 + 5 / 6 * ((f + 1) % 2 : ℕ))
/-- Fork rounding loss. -/
def lossF (m : ℕ) : ℚ := localF (16 * m % 27) (16 * m / 27 - 4)
/-- Residue table of the double tree. -/
def localT (k : ℕ) : ℚ := if k = 1 then 0 else if k = 3 then 5 / 3 else 19 / 12
/-- Double-tree rounding loss. -/
def lossT (m : ℕ) : ℚ := localT (m % 4)
/-- Optimal star numerator. -/
def S (m : ℕ) : ℚ := 13 * (m : ℚ) ^ 2 / 2 - 14 * m - 4 - lossS m
/-- Optimal path numerator. -/
def P (m : ℕ) : ℚ := 13 * (m : ℚ) ^ 2 / 2 - 12 * m - 149 / 2 - lossP m
/-- Fork numerator bound, sharp from seventeen edges. -/
def F (m : ℕ) : ℚ := 533 * (m : ℚ) ^ 2 / 81 - 97 * m / 6 - 61 / 2 - lossF m
/-- Double-tree numerator bound, sharp from seventeen edges. -/
def T (m : ℕ) : ℚ := 79 * (m : ℚ) ^ 2 / 12 - 107 * m / 6 - 27 / 4 - lossT m
/-- Maximum of the four candidate numerators. -/
def best (m : ℕ) : ℚ := max (max (S m) (P m)) (max (F m) (T m))
theorem localF_bounds (j f : ℕ) (hj : j < 27) : 0 ≤ localF j f ∧ localF j f ≤ 128 / 81 := by sorry
theorem lossF_sharp : lossF 28 = 128 / 81 := by sorry
theorem boundary_gaps : P 35 - S 35 = 1 ∧ P 36 = S 36 ∧ P 37 - S 37 = 5 ∧ P 37 - F 37 = 1 / 3 ∧ F 38 - P 38 = 11 / 6 ∧ T 525 - F 525 = 1 / 3 ∧ F 526 - T 526 = 1 / 6 := by sorry
variable {m : ℕ}
theorem maximizers (hm : 16 ≤ m) : (best m = S m ↔ m ≤ 34 ∨ m = 36) ∧ (best m = P m ↔ 35 ≤ m ∧ m ≤ 37) ∧ (best m = F m ↔ (38 ≤ m ∧ m ≤ 524) ∨ m = 526) ∧ (best m = T m ↔ m = 525 ∨ 527 ≤ m) := by sorry
theorem tie_iff (hm : 16 ≤ m) : ((best m = S m ∧ best m = P m) ∨ (best m = S m ∧ best m = F m) ∨ (best m = S m ∧ best m = T m) ∨ (best m = P m ∧ best m = F m) ∨ (best m = P m ∧ best m = T m) ∨ (best m = F m ∧ best m = T m)) ↔ m = 36 := by sorry
theorem all_ties (hm : 16 ≤ m) : (S m = P m ↔ m = 36) ∧ S m ≠ F m ∧ S m ≠ T m ∧ P m ≠ F m ∧ P m ≠ T m ∧ F m ≠ T m := by sorry
end Kemeny.Switch
end SwitchSource
noncomputable section RoundingSource
namespace Kemeny.Rounding
open Kemeny.Switch
/-- Two nonnegative integers differing by at most one. -/
def balanced (a b : ℕ) : Prop := a ≤ b + 1 ∧ b ≤ a + 1
/-- Squared difference in the rational field. -/
def diff (a b : ℕ) : ℚ := ((a : ℚ) - b) ^ 2
/-- Parity as zero or one in the rational field. -/
def parity (s : ℕ) : ℚ := (s % 2 : ℕ)
variable {m a b c d s : ℕ}
/-- Lower rounding candidate for the pair sum. -/
def floorF (m : ℕ) : ℕ := 16 * m / 27 - 4
/-- Unconstrained real optimum for the pair sum expressed as a rational. -/
def target (m : ℕ) : ℚ := 16 * (m : ℚ) / 27 - 4
/-- Minimum residual cost at fixed pair sum. -/
def B (m s : ℕ) : ℚ := 9 / 2 * ((s : ℚ) - target m)^2 + 5 / 6 * parity s
/-- Upper rounding candidate for the pair sum. -/
def ceilF (m : ℕ) : ℕ := (16 * m + 26) / 27 - 4
theorem floor_ceil_min (hm : 16 ≤ m) : lossF m = min (B m (floorF m)) (B m (ceilF m)) := by sorry
theorem fork_tie (hm : 16 ≤ m) : B m (floorF m) = B m (floorF m + 1) ↔ m % 27 = 1 ∨ m % 27 = 26 := by sorry
/-- Winning sums among two consecutive candidates, allowing ties. -/
def optimalSum (m s : ℕ) : Prop :=
  (s = floorF m ∧ B m (floorF m) ≤ B m (floorF m + 1)) ∨
  (s = floorF m + 1 ∧ B m (floorF m + 1) ≤ B m (floorF m))
theorem B_min (hm : 16 ≤ m) (s : ℕ) : lossF m ≤ B m s ∧ (B m s = lossF m ↔ optimalSum m s) := by sorry
/-- Residual loss of two chosen fork lengths. -/
def fork (m a b : ℕ) : ℚ :=
  9 / 2 * (((a+b : ℕ) : ℚ) - target m)^2 + 5 / 6 * diff a b
theorem fork_min (hm : 16 ≤ m) (a b : ℕ) : lossF m ≤ fork m a b ∧ (fork m a b = lossF m ↔ balanced a b ∧ optimalSum m (a+b)) := by sorry
theorem fork_feasible (hm : 17 ≤ m) (hs : optimalSum m s) : ∃ a b c : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧ a+b = s ∧ a+b+c+7 = m ∧ fork m a b = lossF m := by sorry
theorem fork_attains (hm : 17 ≤ m) : ∃ a b c : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧ a+b+c+7 = m ∧ fork m a b = lossF m := by sorry
theorem fork_two_sums (hm : 16 ≤ m) : (∃ s t, optimalSum m s ∧ optimalSum m t ∧ s ≠ t) ↔ m % 27 = 1 ∨ m % 27 = 26 := by sorry
/-- Loss from imbalance between and within sides. -/
def doubleTree (a b c d : ℕ) : ℚ :=
  3 / 4 * diff (a+b) (c+d) + 5 / 6 * (diff a b + diff c d)
theorem tree_min (hs : a+b+(c+d)+5 = m) : lossT m ≤ doubleTree a b c d ∧ (doubleTree a b c d = lossT m ↔ balanced (a+b) (c+d) ∧ balanced a b ∧ balanced c d) := by sorry
theorem tree_attains (hm : 17 ≤ m) : ∃ a b c d : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧ 3 ≤ d ∧ a+b+(c+d)+5 = m ∧ doubleTree a b c d = lossT m := by sorry
/-- Residual path loss. -/
def path (a b : ℕ) : ℚ := 3 / 2 * diff a b
theorem path_min (hs : a+b+9 = m) : lossP m ≤ path a b ∧ (path a b = lossP m ↔ balanced a b) := by sorry
theorem path_attains (hm : 16 ≤ m) : ∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ a+b+9 = m ∧ path a b = lossP m := by sorry
/-- Quadratic excess above the two adjacent choices. -/
def excess (q x : ℕ) : ℚ := ((x : ℚ)-q) * ((x : ℚ)-q-1)
/-- Sum of the four squared deviations with coefficient two. -/
def star (m a b c d : ℕ) : ℚ :=
  let t := ((m : ℚ)-4)/4
  2 * (((a : ℚ)-t)^2 + ((b : ℚ)-t)^2 + ((c : ℚ)-t)^2 + ((d : ℚ)-t)^2)
theorem star_min (hs : a+b+c+d+4 = m) :
    let q := (m-4)/4
    lossS m ≤ star m a b c d ∧
    (star m a b c d = lossS m ↔
      (q ≤ a ∧ a ≤ q+1) ∧ (q ≤ b ∧ b ≤ q+1) ∧ (q ≤ c ∧ c ≤ q+1) ∧ (q ≤ d ∧ d ≤ q+1)) := by sorry
theorem star_attains (hm : 16 ≤ m) : ∃ a b c d : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧ 3 ≤ d ∧ a+b+c+d+4 = m ∧ star m a b c d = lossS m := by sorry
end Kemeny.Rounding
end RoundingSource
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
noncomputable section CapsSource
namespace Kemeny.Bounds
/-- Signed list inner product. -/
def idot (x y : List Int) : Int := (List.zipWith (· * ·) x y).sum
/-- Integer checks of the active block, zero total shift, cost and drift. -/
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
theorem stationary_faces : face row000 [-15,12,12,12,-15,12,12,-15,-15] 81 [[15,20,22,22],[20,15,22,22],[22,22,15,20],[22,22,20,15]] = true ∧ face row001 [-24,12,12,12,-24,-36,12,36] 366 [[15,20,23],[20,15,23],[23,23,15]] = true ∧ face row003 [-54,12,-54,12,36,12,36] 894 [[15,24],[24,15]] = true ∧ face row004 [-12,12,-12,12,-12,12,-12,12] 48 [[15,21,21,21],[21,15,21,21],[21,21,15,21],[21,21,21,15]] = true := by sorry
open Kemeny.Switch
theorem discard106 {m : ℕ} (hm : 16 ≤ m) {c t : ℚ} (hc : c ≤ 13 / 2) (ht : 16*c - t ≤ 179 / 2) : c*(m : ℚ)^2 - t*m < S m := by sorry
theorem discardE {m : ℕ} (hm : 16 ≤ m) : 533*(m : ℚ)^2 / 81 - 56*m/3 < max (S m) (F m) := by sorry
end Kemeny.Bounds
end CapsSource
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
/-- Read an integer coordinate, with a default outside its domain. -/
def get (x : List ℤ) (i : ℕ) := x[i]?.getD 0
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
noncomputable section RowBoundsSource
namespace Kemeny.RowBounds
open Four Bounds Strand CoreCode Doubling
variable {r : Row} {w : Witness}
/-- Lower bound at a strand index. -/
def B (r : Row) (i : E r) : ℤ := readAt r.b i.val
end Kemeny.RowBounds
end RowBoundsSource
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
noncomputable section FaceTheorySource
namespace Kemeny.Face
open Bounds Four Offsets Doubling
variable {r : Row} {u : Witness} {q : List ℤ} {L : ℤ} {M : List (List ℕ)}
/-- Stationary offset from an integer vector scaled by twelve. -/
def shift (r : Row) (q : List ℤ) (i : E r) : ℝ := (Trace.get q i.val : ℝ)/12
/-- Matrix times the offset before division by scale factors. -/
def image (r : Row) (q : List ℤ) := r.h.map (fun a => idot (a.map Int.ofNat) q)
/-- Constant part of the marginal loss. -/
def cost (r : Row) (u : Witness) (q : List ℤ) (i : E r) :=
  -(r.t : ℝ)/den r - 2 * action (table r u) (shift r q) i
/-- Total marginal loss at the chosen mass. -/
def drift (r : Row) (u : Witness) (q : List ℤ) (m : ℝ) (i : E r) :=
  m * gap (table r u) (vec r) i + cost r u q i
/-- Difference from the stationary point on the face. -/
def residual (r : Row) (q : List ℤ) (m : ℝ) (x : E r → ℝ) (i : E r) :=
  x i - m * vec r i - shift r q i
theorem signed {x y : List ℤ} {k : ℕ} (hx : x.length = k) (hy : y.length = k) : idot x y = ∑ i : Fin k, Trace.get x i.val * Trace.get y i.val := by sorry
variable (h : check r = true) (hw : checkMatrix r u = true) (hf : face r q L M = true)
include hf in
theorem data : q.length = r.b.length ∧ q.sum = 0 ∧ idot (image r q) q + 12*r.denom*L = 0 := by sorry
include h hw hf
theorem action_shift (i : E r) : 12 * (r.denom : ℝ) * action (table r u) (shift r q) i = Trace.get (image r q) i.val := by sorry
theorem energy_shift : form (table r u) (shift r q) = -(L:ℝ)/12 := by sorry
theorem local_cost (m : ℝ) (hm : 16 ≤ m) (i : E r) : if readAt r.p i.val = 0 then shift r q i = valAt r r.b i ∧ 17 ≤ drift r u q m i else gap (table r u) (vec r) i = 0 ∧ cost r u q i = 0 := by sorry
variable {x : E r → ℝ} {m : ℝ}
omit hw in
theorem centered (hs : ∑ i, x i = m) : ∑ i, residual r q m x i = 0 := by sorry
theorem expansion (hs : ∑ i, x i = m) : form (table r u) x = m^2 * (r.c / den r) - m * (r.t / den r) - L/12 - (∑ i, drift r u q m i * (x i - valAt r r.b i)) + form (table r u) (residual r q m x) := by sorry
/-- Every inactive length equals its baseline. -/
def Pinned (r : Row) (z : List ℕ) : Prop :=
  ∀ i : E r, readAt r.p i.val = 0 → readAt z i.val = readAt r.b i.val
theorem penalty {n : ℕ} {l : E r → ℤ} (hn : 16 ≤ n) (ha : admissible (RowBounds.B r) n l) (hp : ¬ Pinned r (RowList.pack r l)) : form (table r u) (liftInt l) ≤ (n:ℝ)^2 * (r.c / den r) - n * (r.t / den r) - L/12 - 17 := by sorry
/-- Check minima of the two inactive coefficients scaled by 54 and 2. -/
def minimaOK (r : Row) (q : List ℤ) (g54 w2 : ℤ) : Bool :=
  let is := (List.range r.b.length).filter fun i => readAt r.p i == 0
  let d : ℤ := (r.denom:ℤ)*r.p.sum
  let gs := is.map fun i => 108*((r.c:ℤ) - readAt (mulRow r r.p) i)
  let ws := is.map fun i => -12*(r.t:ℤ)-2*r.p.sum*Trace.get (image r q) i
  gs.all (fun a => g54*d ≤ a) && gs.contains (g54*d) &&
  ws.all (fun a => 6*w2*d ≤ a) && ws.contains (6*w2*d)
omit h hw hf in
theorem inactive_minima : minimaOK row000 [-15,12,12,12,-15,12,12,-15,-15] 189 5 = true ∧ minimaOK row001 [-24,12,12,12,-24,-36,12,36] 47 8 = true ∧ minimaOK row003 [-54,12,-54,12,36,12,36] 27 18 = true ∧ minimaOK row004 [-12,12,-12,12,-12,12,-12,12] 189 4 = true := by sorry
end Kemeny.Face
end FaceTheorySource
noncomputable section FourFormsSource
namespace Kemeny.FourOpt
open Four Bounds Face RowList Offsets RowBounds Switch Rounding
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {u : Witness} {m : ℕ} {x : List ℕ}
/-- Balanced active star cycles and prescribed bridges. -/
def goodS (m : ℕ) (x : List ℕ) : Prop :=
  let q := (m-4)/4
  ∃ a b c d : ℕ, x = [a,1,b,1,c,1,d,1] ∧ a+b+c+d+4 = m ∧ (q ≤ a ∧ a ≤ q+1) ∧ (q ≤ b ∧ b ≤ q+1) ∧ (q ≤ c ∧ c ≤ q+1) ∧ (q ≤ d ∧ d ≤ q+1)
theorem breakS (h : covers row004.b x) (hs : x.sum = m) (hp : Pinned row004 x) : ∃ a b c d : ℕ, x = [a,1,b,1,c,1,d,1] ∧ a+b+c+d+4 = m := by sorry
theorem evalS {l : E row004 → ℤ} (hw : checkMatrix row004 u = true) (hl : admissible (RowBounds.B row004) m l) {a b c d : ℕ} (hx : pack row004 l = [a,1,b,1,c,1,d,1]) (hs : a+b+c+d+4 = m) : form (table row004 u) (liftInt l) = ((S m + lossS m - star m a b c d : ℚ) : ℝ) := by sorry
theorem legalS {a b c d : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hd : 3 ≤ d) (hs : a+b+c+d+4 = m) : admissible (RowBounds.B row004) m (unpack row004 [a,1,b,1,c,1,d,1]) := by sorry
/-- Balanced path ends with all other lengths fixed. -/
def goodP (m : ℕ) (x : List ℕ) : Prop :=
  ∃ a b : ℕ, x = [a,1,b,1,3,1,3] ∧ a+b+9 = m ∧ balanced a b
theorem breakP (h : covers row003.b x) (hs : x.sum = m) (hp : Pinned row003 x) : ∃ a b : ℕ, x = [a,1,b,1,3,1,3] ∧ a+b+9 = m := by sorry
theorem evalP {l : E row003 → ℤ} (hw : checkMatrix row003 u = true) (hl : admissible (RowBounds.B row003) m l) {a b : ℕ} (hx : pack row003 l = [a,1,b,1,3,1,3]) (hs : a+b+9 = m) : form (table row003 u) (liftInt l) = ((P m + lossP m - path a b : ℚ) : ℝ) := by sorry
theorem legalP {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hs : a+b+9 = m) : admissible (RowBounds.B row003) m (unpack row003 [a,1,b,1,3,1,3]) := by sorry
/-- Balanced fork pair at an optimal sum and the remaining leaf. -/
def goodF (m : ℕ) (x : List ℕ) : Prop :=
  ∃ a b c : ℕ, x = [a,1,1,1,b,c,1,3] ∧ a+b+c+7 = m ∧ balanced a b ∧ optimalSum m (a+b)
theorem breakF (h : covers row001.b x) (hs : x.sum = m) (hp : Pinned row001 x) : ∃ a b c : ℕ, x = [a,1,1,1,b,c,1,3] ∧ a+b+c+7 = m := by sorry
theorem evalF {l : E row001 → ℤ} (hw : checkMatrix row001 u = true) (hl : admissible (RowBounds.B row001) m l) {a b c : ℕ} (hx : pack row001 l = [a,1,1,1,b,c,1,3]) (hs : a+b+c+7 = m) : form (table row001 u) (liftInt l) = ((F m + lossF m - fork m a b : ℚ) : ℝ) := by sorry
theorem legalF {a b c : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hs : a+b+c+7 = m) : admissible (RowBounds.B row001) m (unpack row001 [a,1,1,1,b,c,1,3]) := by sorry
/-- Balanced sides and balanced pairs on the double tree. -/
def goodT (m : ℕ) (x : List ℕ) : Prop :=
  ∃ a b c d : ℕ, x = [a,1,1,1,b,1,1,c,d] ∧ a+b+(c+d)+5 = m ∧ balanced (a+b) (c+d) ∧ balanced a b ∧ balanced c d
theorem breakT (h : covers row000.b x) (hs : x.sum = m) (hp : Pinned row000 x) : ∃ a b c d : ℕ, x = [a,1,1,1,b,1,1,c,d] ∧ a+b+(c+d)+5 = m := by sorry
theorem evalT {l : E row000 → ℤ} (hw : checkMatrix row000 u = true) (hl : admissible (RowBounds.B row000) m l) {a b c d : ℕ} (hx : pack row000 l = [a,1,1,1,b,1,1,c,d]) (hs : a+b+(c+d)+5 = m) : form (table row000 u) (liftInt l) = ((T m + lossT m - doubleTree a b c d : ℚ) : ℝ) := by sorry
theorem legalT {a b c d : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hd : 3 ≤ d) (hs : a+b+(c+d)+5 = m) : admissible (RowBounds.B row000) m (unpack row000 [a,1,1,1,b,1,1,c,d]) := by sorry
end Kemeny.FourOpt
end FourFormsSource
noncomputable section FourOptSource
namespace Kemeny.FourOpt
open Four Bounds Face RowList Offsets RowBounds Switch Rounding
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {u : Witness} {m : ℕ} {x : List ℕ}
theorem boundS (hw : checkMatrix row004 u = true) {l : E row004 → ℤ} (hl : admissible (RowBounds.B row004) m l) (hm : 16 ≤ m) : form (table row004 u) (liftInt l) ≤ (S m : ℝ) ∧ (form (table row004 u) (liftInt l) = (S m : ℝ) ↔ goodS m (pack row004 l)) := by sorry
theorem attainS (hm : 16 ≤ m) : ∃ l, admissible (RowBounds.B row004) m l ∧ goodS m (pack row004 l) := by sorry
theorem boundP (hw : checkMatrix row003 u = true) {l : E row003 → ℤ} (hl : admissible (RowBounds.B row003) m l) (hm : 16 ≤ m) : form (table row003 u) (liftInt l) ≤ (P m : ℝ) ∧ (form (table row003 u) (liftInt l) = (P m : ℝ) ↔ goodP m (pack row003 l)) := by sorry
theorem attainP (hm : 16 ≤ m) : ∃ l, admissible (RowBounds.B row003) m l ∧ goodP m (pack row003 l) := by sorry
theorem boundF (hw : checkMatrix row001 u = true) {l : E row001 → ℤ} (hl : admissible (RowBounds.B row001) m l) (hm : 16 ≤ m) : form (table row001 u) (liftInt l) ≤ (F m : ℝ) ∧ (form (table row001 u) (liftInt l) = (F m : ℝ) ↔ goodF m (pack row001 l)) := by sorry
theorem attainF (hm : 17 ≤ m) {s : ℕ} (ho : optimalSum m s) : ∃ l, admissible (RowBounds.B row001) m l ∧ goodF m (pack row001 l) ∧ readAt (pack row001 l) 5 + s + 7 = m := by sorry
theorem boundT (hw : checkMatrix row000 u = true) {l : E row000 → ℤ} (hl : admissible (RowBounds.B row000) m l) (hm : 16 ≤ m) : form (table row000 u) (liftInt l) ≤ (T m : ℝ) ∧ (form (table row000 u) (liftInt l) = (T m : ℝ) ↔ goodT m (pack row000 l)) := by sorry
theorem attainT (hm : 17 ≤ m) : ∃ l, admissible (RowBounds.B row000) m l ∧ goodT m (pack row000 l) := by sorry
end Kemeny.FourOpt
end FourOptSource
noncomputable section FourRivalsSource
namespace Kemeny.FourOpt
open Four Bounds RowList Offsets RowBounds Switch
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {u : Witness} {m : ℕ} {x : List ℕ}
variable {r : Row} {l : E r → ℤ}
theorem ceilings (h : check r = true) (hw : checkMatrix r u = true) (hl : admissible (B r) m l) : form (table r u) (liftInt l) ≤ (((r.c : ℚ)/(r.denom*r.p.sum)*(m:ℚ)^2 - r.t/(r.denom*r.p.sum)*m : ℚ) : ℝ) := by sorry
theorem exclude (h : check r = true) (hw : checkMatrix r u = true) (hl : admissible (B r) m l) (hm : 16 ≤ m) (nt : r.tag ≠ row000.tag) (nf : r.tag ≠ row001.tag) (np : r.tag ≠ row003.tag) (ns : r.tag ≠ row004.tag) : form (table r u) (liftInt l) < (best m : ℝ) := by sorry
/-- Unrounded difference between fork and path. -/
def U (m : ℕ) : ℚ := 13*(m:ℚ)^2/162-25*m/6+44
/-- Unrounded difference between double tree and fork. -/
def V (m : ℕ) : ℚ := (m:ℚ)*(m-540)/324+95/4
theorem differences (m : ℕ) : P m - S m = 2*(m:ℚ)-141/2 + lossS m - lossP m ∧ F m - P m = U m + lossP m - lossF m ∧ T m - F m = V m + lossF m - lossT m := by sorry
theorem reversal_table : U 16 = -172/81 ∧ U 36 = -2 ∧ U 37 = -25/81 ∧ lossP 37 = 0 ∧ U 38 = 125/81 ∧ lossP 38 = 3/2 ∧ U 39 = 32/9 ∧ V 16 = -689/324 ∧ V 524 = -689/324 ∧ V 525 = -5/9 ∧ V 526 = 331/324 ∧ lossF 525 = 8/9 ∧ lossF 526 = 32/81 ∧ lossT 525 = 0 ∧ lossT 526 = 19/12 ∧ V 527 = 211/81 := by sorry
theorem windows (hm : 16 ≤ m) : (m ≤ 36 → U m ≤ -2) ∧ (39 ≤ m → 32/9 ≤ U m ∧ U m < U (m+1)) ∧ (m ≤ 524 → V m ≤ -689/324) ∧ (527 ≤ m → 211/81 ≤ V m ∧ V m < V (m+1)) := by sorry
end Kemeny.FourOpt
end FourRivalsSource
noncomputable section RowIsoSource
namespace Kemeny.RowIso
open Four Bounds CoreCode Strand Doubling
variable {r s : Row} {u v : Witness}
/-- An isomorphism of paired cores preserving all lengths. -/
def Same (r : Row) (u : Witness) (s : Row) (v : Witness) (x : E r → ℤ) (y : E s → ℤ) :=
  ∃ φ : Iso (model r u) (model s v), ∀ a, x a.1 = y (φ.toDart a).1
end Kemeny.RowIso
end RowIsoSource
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
end Kemeny.DartPerm
end DartPermSource
noncomputable section FourPermSource
namespace Kemeny.FourOpt
open Four Bounds RowList Rounding DartPerm RowIso
variable {u v : Witness} {m : ℕ} {x y : List ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
/-- Paired star dart tails in row order. -/
def tailsS : List ℕ := [0,0,0,4,1,1,1,4,2,2,2,4,3,3,3,4]
/-- Paired path dart tails in row order. -/
def tailsP : List ℕ := [0,0,0,2,1,1,1,3,2,2,2,3,3,3]
/-- Paired fork dart tails in row order. -/
def tailsF : List ℕ := [0,0,0,1,1,2,1,4,2,2,3,3,3,4,4,4]
/-- Paired double-tree dart tails in row order. -/
def tailsT : List ℕ := [0,0,0,1,1,2,1,3,2,2,3,4,3,5,4,4,5,5]
/-- Canonical ordering of the four active star lengths. -/
def normS (m : ℕ) : List ℕ := [(m-4)/4,1,(m-3)/4,1,(m-2)/4,1,(m-1)/4,1]
theorem normalizeS (hu : checkMatrix row004 u = true) (ht : u.tails = tailsS) (hx : goodS m x) : Same row004 u row004 u (unpack row004 x) (unpack row004 (normS m)) := by sorry
/-- Canonical ordering of the two path ends. -/
def normP (m : ℕ) : List ℕ := [(m-9)/2,1,(m-8)/2,1,3,1,3]
theorem normalizeP (hu : checkMatrix row003 u = true) (ht : u.tails = tailsP) (hx : goodP m x) : Same row003 u row003 u (unpack row003 x) (unpack row003 (normP m)) := by sorry
/-- Canonical fork lengths at given distinguished leaf length. -/
def normF (m s : ℕ) : List ℕ := [(m-7-s)/2,1,1,1,(m-6-s)/2,s,1,3]
theorem normalizeF (hu : checkMatrix row001 u = true) (ht : u.tails = tailsF) (hx : goodF m x) {s : ℕ} (es : readAt x 5 = s) : Same row001 u row001 u (unpack row001 x) (unpack row001 (normF m s)) := by sorry
/-- Canonical side and within-side ordering. -/
def normT (m : ℕ) : List ℕ := [((m-5)/2)/2,1,1,1,((m-5)/2+1)/2,1,1,((m-4)/2)/2,((m-4)/2+1)/2]
theorem normalizeT (hu : checkMatrix row000 u = true) (ht : u.tails = tailsT) (hx : goodT m x) : Same row000 u row000 u (unpack row000 x) (unpack row000 (normT m)) := by sorry
end Kemeny.FourOpt
end FourPermSource
noncomputable section FourClassSource
namespace Kemeny.FourOpt
open Four Bounds RowList Rounding DartPerm RowIso
variable {u v : Witness} {m : ℕ} {x y : List ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open CoreCode Strand Doubling
theorem through {r : Row} {z : List ℕ} (et : u.tails = v.tails) (ha : Same r u r u (unpack r x) (unpack r z)) (hb : Same r v r v (unpack r y) (unpack r z)) : Same r u r v (unpack r x) (unpack r y) := by sorry
theorem classS (hu : checkMatrix row004 u = true) (hv : checkMatrix row004 v = true) (ht : u.tails = tailsS) (hk : v.tails = tailsS) (hx : goodS m x) (hy : goodS m y) : Same row004 u row004 v (unpack row004 x) (unpack row004 y) := by sorry
theorem classP (hu : checkMatrix row003 u = true) (hv : checkMatrix row003 v = true) (ht : u.tails = tailsP) (hk : v.tails = tailsP) (hx : goodP m x) (hy : goodP m y) : Same row003 u row003 v (unpack row003 x) (unpack row003 y) := by sorry
theorem classF (hu : checkMatrix row001 u = true) (hv : checkMatrix row001 v = true) (ht : u.tails = tailsF) (hk : v.tails = tailsF) (hx : goodF m x) (hy : goodF m y) (h : readAt x 5 = readAt y 5) : Same row001 u row001 v (unpack row001 x) (unpack row001 y) := by sorry
theorem classT (hu : checkMatrix row000 u = true) (hv : checkMatrix row000 v = true) (ht : u.tails = tailsT) (hk : v.tails = tailsT) (hx : goodT m x) (hy : goodT m y) : Same row000 u row000 v (unpack row000 x) (unpack row000 y) := by sorry
theorem largest (hm : 26 ≤ m) (hx : goodF m x) (i : E row001) : readAt x i.val ≤ readAt x 5 := by sorry
theorem distinguish (hm : 16 ≤ m) (hx : goodF m x) (hy : goodF m y) (h : Same row001 u row001 v (unpack row001 x) (unpack row001 y)) : readAt x 5 = readAt y 5 := by sorry
end Kemeny.FourOpt
end FourClassSource
