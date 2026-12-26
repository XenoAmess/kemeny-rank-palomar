module
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.BigOperators
@[expose] public section
noncomputable section RowOrderSource
namespace Kemeny.Census
variable {V : Type}
/-- Residual degree and multiplicities to earlier vertices. -/
abbrev Color := ℕ × List ℕ
/-- Finite array of dart counts. -/
abbrev Matrix := List (List ℕ)
/-- Adjacent entries with equal history are in nonincreasing order of the new count. -/
def Ordered (c : V → Color) (f : V → ℕ) (l : List V) :=
  ∀ (p : List V) (a b : V) (s : List V), l = p ++ a::b::s → c a = c b → f b ≤ f a
theorem ordered (c : V → Color) (f : V → ℕ) (l : List V) : ∃ w, List.Perm w l ∧ w.map c = l.map c ∧ Ordered c f w := by sorry
/-- Record the current row and subtract the prescribed count. -/
def update (c : Color) (x : ℕ) : Color := (c.1-x,x::c.2)
/-- Recover the previous color after a feasible update. -/
def prev (c : Color) : Color := (c.1 + c.2.headD 0,c.2.tail)
/-- The most recent multiplicity. -/
def value (c : Color) := c.2.headD 0
/-- Check the adjacent equal-color restriction. -/
def compatibleNext (c : Color) (ds : List Color) (x : ℕ) (ys : List ℕ) : Bool :=
  match ds, ys with
  | d::_,y::_ => c != d || y ≤ x
  | _,_ => true
/-- Enumerate a row including the remaining even number of loop darts. -/
def options : List Color → ℕ → List (ℕ × List ℕ × List Color)
  | [], d => if d % 2 == 0 then [(d,[],[])] else []
  | a::t, d => (List.range (min a.1 d + 1)).flatMap fun x =>
    ((options t (d-x)).filter (fun o => compatibleNext a t x o.2.1)).map fun o =>
      (o.1,x::o.2.1,update a x::o.2.2)
theorem allowed (l : List V) (c : V → Color) (f : V → ℕ) (loop : ℕ) (he : loop % 2 = 0) (hc : ∀ v ∈ l, f v ≤ (c v).1) (hs : Ordered c f l) : (loop,l.map f,l.map (fun v => update (c v) (f v))) ∈ options (l.map c) (loop+(l.map f).sum) := by sorry
end Kemeny.Census
end RowOrderSource
noncomputable section RowGrowthSource
namespace Kemeny.Census
variable {V : Type}
/-- Adjacency matrix in a vertex ordering. -/
def grid (M : V → V → ℕ) (l : List V) := l.map fun v => l.map (M v)
/-- Adjoin a row and the matching column. -/
def extend (d : ℕ) (xs : List ℕ) (m : Matrix) : Matrix :=
  (d::xs) :: List.zipWith List.cons xs m
/-- Generate the arrays recursively from residual data. -/
def grow : ℕ → List Color → List Matrix
  | 0, [] => [[]]
  | n+1, a::ds => (options ds a.1).flatMap fun p =>
    (grow n p.2.2).map (extend p.1 p.2.1)
  | _,_ => []
theorem grid_cons {M : V → V → ℕ} (hs : ∀ x y, M x y = M y x) (a : V) (l : List V) : grid M (a::l) = extend (M a a) (l.map (M a)) (grid M l) := by sorry
theorem undo {c : V → Color} {f : V → ℕ} {u w : List V} (hw : w.Perm u) (hf : ∀ v ∈ u, f v ≤ (c v).1) (he : w.map (fun v => update (c v) (f v)) = u.map (fun v => update (c v) (f v))) : w.map c = u.map c ∧ w.map f = u.map f := by sorry
theorem generate {M : V → V → ℕ} (hs : ∀ x y, M x y = M y x) (he : ∀ x, M x x % 2 = 0) (n : ℕ) (l : List V) (c : V → Color) (hl : l.length = n) (hc : ∀ x ∈ l, (c x).1 = (l.map (M x)).sum) : ∃ w, w.Perm l ∧ w.map c = l.map c ∧ grid M w ∈ grow n (l.map c) := by sorry
end Kemeny.Census
end RowGrowthSource
noncomputable section Degrees4Source
namespace Kemeny.Census
/-- Nondecreasing degrees of prescribed total excess above two. -/
def split : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, t, _ => if t == 0 then [[]] else []
  | n+1, t, p => ((List.range (t+1)).filter (fun a => p ≤ a+2)).flatMap fun a =>
      (split n (t-a) (a+2)).map (List.cons (a+2))
/-- All admissible degree profiles for cycle rank four. -/
def profiles := (List.range 6).flatMap fun i => split (i+1) 6 3
/-- Arrays generated from one initial degree profile. -/
def arrays (d : List ℕ) := grow d.length (d.map (fun k => (k,[])))
theorem split_mem (l : List ℕ) {t p : ℕ} (hp : 3 ≤ p) (hl : ∀ x ∈ l, p ≤ x) (hs : l.Pairwise (· ≤ ·)) (ht : l.sum = t + 2*l.length) : l ∈ split l.length t p := by sorry
theorem profiles_mem {l : List ℕ} (hl : ∀ x ∈ l, 3 ≤ x) (hs : l.Pairwise (· ≤ ·)) (ht : l.sum = 6+2*l.length) : l ∈ profiles := by sorry
theorem classified {V : Type} (l : List V) (M : V → V → ℕ) (f : V → ℕ) (hm : ∀ x y, M x y = M y x) (he : ∀ x, M x x % 2 = 0) (hf : ∀ x ∈ l, f x = (l.map (M x)).sum) (hd : ∀ x ∈ l, 3 ≤ f x) (ht : (l.map f).sum = 6+2*l.length) : ∃ d ∈ profiles, ∃ w, w.Perm l ∧ grid M w ∈ arrays d := by sorry
theorem list_profiles : profiles = [[8],[3,7],[4,6],[5,5],[3,3,6],[3,4,5],[4,4,4],[3,3,3,5],[3,3,4,4], [3,3,3,3,4],[3,3,3,3,3,3]] := by sorry
end Kemeny.Census
end Degrees4Source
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
noncomputable section CompressSource
namespace Kemeny.Strand
variable {D V : Type*} [Fintype D] [DecidableEq V]
/-- The set of branch vertices. -/
def vertices [Fintype V] (G : DartGraph D V) := Finset.univ.filter (fun v => 3 ≤ G.degree v)
end Kemeny.Strand
end CompressSource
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
noncomputable section GraphMatrixSource
namespace Kemeny.Census
open CoreCode Strand DartGraph Doubling
variable {D V : Type} [Fintype D] [DecidableEq V]
/-- Number of darts from one vertex to another. -/
def mult (G : DartGraph D V) (x y : V) :=
  ∑ i, if G.tail i = x ∧ G.tail (G.rev i) = y then 1 else 0
theorem mult_symm (G : DartGraph D V) (x y : V) : mult G x y = mult G y x := by sorry
theorem loops {I : Type} [Fintype I] (f : Dart I → V) (x : V) : mult (pairedCore f) x x % 2 = 0 := by sorry
theorem pos_of_dart (G : DartGraph D V) (i : D) : 0 < mult G (G.tail i) (G.tail (G.rev i)) := by sorry
theorem mass (G : DartGraph D V) (l : List V) (hl : l.Nodup) (hc : ∀ i, G.tail i ∈ l) (x : V) : G.degree x = (l.map (mult G x)).sum := by sorry
theorem degrees_sum (G : DartGraph D V) (l : List V) (hl : l.Nodup) (hc : ∀ i, G.tail i ∈ l) : (l.map G.degree).sum = Fintype.card D := by sorry
theorem generated (c : Code 4) : ∃ d ∈ profiles, ∃ l, l.Nodup ∧ (∀ v, v ∈ l ↔ v ∈ vertices (gr c)) ∧ grid (mult (gr c)) l ∈ arrays d := by sorry
end Kemeny.Census
end GraphMatrixSource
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
theorem checked : ∀ d ∈ ids, Verified d := by sorry
end Kemeny.Four
end CheckedRowsSource
noncomputable section SealsSource
namespace Kemeny.Census
open Four Bounds
/-- Direct counts on paired consecutive dart labels. -/
def tally (l : List ℕ) (x y : ℕ) : ℕ :=
  ((List.range l.length).map fun i =>
    if readAt l i = x ∧ readAt l (Bounds.rev i) = y then 1 else 0).sum
/-- Certificate of separation or relabeling. -/
inductive Seal where
  | cut (s : List ℕ)
  | keep (d : ℕ × List ℕ) (p : List ℕ)
/-- Verify a nonempty proper cut or a matching complete matrix. -/
def approve (m : Matrix) : Seal → Bool
  | .cut s =>
    (List.range m.length).any (fun i => i ∈ s) &&
    (List.range m.length).any (fun j => j ∉ s) &&
    (List.range m.length).all (fun i => (List.range m.length).all fun j =>
      (i ∉ s) || j ∈ s || entry m i j == 0)
  | .keep d p =>
    decide (d ∈ ids) && decide p.Nodup && d.2.all (fun x => x ∈ p) &&
    p.length == m.length && grid (tally d.2) p == m
/-- Pair each generated array with a valid certificate. -/
def scan : List Matrix → List Seal → Bool
  | [], [] => true
  | m::ms,t::ts => approve m t && scan ms ts
  | _,_ => false
/-- Every array for this degree sequence has a certificate. -/
def done (d : List ℕ) := ∀ m ∈ arrays d, ∃ s, approve m s = true
theorem scan_sound {d : List ℕ} (ts : List Seal) (ht : scan (arrays d) ts = true) : done d := by sorry
end Kemeny.Census
end SealsSource
noncomputable section AllProfilesSource
namespace Kemeny.Census
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
theorem all_profiles : ∀ d ∈ profiles, done d := by sorry
end Kemeny.Census
end AllProfilesSource
noncomputable section FiberMatchSource
namespace Kemeny.Census
open Strand Doubling CoreCode
variable {I J : Type} [Fintype I] [Fintype J]
/-- Ordered endpoints of the underlying unoriented edge. -/
def pair (f : Dart I → ℕ) (i : I) :=
  (min (f (i,false)) (f (i,true)), max (f (i,false)) (f (i,true)))
theorem fiber_size (f : Dart I → ℕ) (x y : ℕ) : 2 * Fintype.card {i // pair f i = (x,y)} = if x ≤ y then mult (pairedCore f) x y + (if x=y then 0 else mult (pairedCore f) y x) else 0 := by sorry
theorem matching {f : Dart I → ℕ} {g : Dart J → ℕ} (eq : ∀ x y, mult (pairedCore f) x y = mult (pairedCore g) x y) : ∃ σ : I ≃ J, ∀ i, pair f i = pair g (σ i) := by sorry
theorem aligned {f : Dart I → ℕ} {g : Dart J → ℕ} (eq : ∀ x y, mult (pairedCore f) x y = mult (pairedCore g) x y) : Nonempty (Iso (pairedCore f) (pairedCore g)) := by sorry
end Kemeny.Census
end FiberMatchSource
noncomputable section GridIsoSource
namespace Kemeny.Census
open Four Bounds CoreCode Doubling Strand
variable {V W I J : Type} [DecidableEq V] [DecidableEq W] [Fintype I] [Fintype J]
  {f : Dart I → V} {g : Dart J → W} {l : List V} {s : List W}
/-- Vertex labels given by list indices. -/
def label (l : List V) (f : Dart I → V) := fun d => l.idxOf (f d)
/-- Replacing vertices by indices preserves the dart graph. -/
def relabel (hf : ∀ d, f d ∈ l) : Iso (pairedCore f) (pairedCore (label l f)) where
  toDart := Equiv.refl _
  rev _ := rfl
  tails i j := (List.idxOf_inj (y:=f j) (hf i)).symm
omit [DecidableEq V] in
theorem entry_at (M : V → V → ℕ) (i j : ℕ) (hi : i < l.length) (hj : j < l.length) : entry (grid M l) i j = M l[i] l[j] := by sorry
theorem marked (hl : l.Nodup) (hf : ∀ d, f d ∈ l) (i j : ℕ) : mult (pairedCore (label l f)) i j = entry (grid (mult (pairedCore f)) l) i j := by sorry
theorem of_grid (hl : l.Nodup) (hf : ∀ d, f d ∈ l) (hs : s.Nodup) (hg : ∀ d, g d ∈ s) (eq : grid (mult (pairedCore f)) l = grid (mult (pairedCore g)) s) : Nonempty (Iso (pairedCore f) (pairedCore g)) := by sorry
theorem counts {r : Row} {w : Witness} (h : checkMatrix r w = true) : tally w.tails = mult (model r w) := by sorry
end Kemeny.Census
end GridIsoSource
noncomputable section RowCodeSource
namespace Kemeny.ReturnCode
open Four Bounds Strand CoreCode Doubling
/-- Index of a listed core. -/
abbrev Index := ↥(ids.toFinset)
/-- Identification of a valid rank-four code with a checked row. -/
def Represents (i : Index) (c : Code 4) : Prop :=
  ∃ (r : Row) (w : Witness), checkMatrix r w = true ∧ w.tails = i.val.2 ∧
    Nonempty (Iso (model r w) (gr c))
end Kemeny.ReturnCode
end RowCodeSource
noncomputable section ExhaustSource
namespace Kemeny.Census
open Four Bounds Strand Doubling CoreCode ReturnCode
theorem no_cut (c : Code 4) {l : List (Finset (Dart (Ed c)))} (hl : l.Nodup) (h : ∀ v, v ∈ l ↔ v ∈ vertices (gr c)) (s : List ℕ) : approve (grid (mult (gr c)) l) (.cut s) ≠ true := by sorry
theorem cover (c : Code 4) : ∃ d ∈ ids, ∀ (r : Row) (w : Witness), checkMatrix r w = true → w.tails = d.2 → Nonempty (Iso (gr c) (model r w)) := by sorry
theorem exactly_one (c : Code 4) : ∃! i : Index, Represents i c := by sorry
theorem same_model {r s : Row} {u v : Witness} (hu : checkMatrix r u = true) (hv : checkMatrix s v = true) (ht : u.tails = v.tails) : Nonempty (Iso (model r u) (model s v)) := by sorry
theorem census : ∃ f : Index → Code 4, Fintype.card Index = 111 ∧ (∀ i, Represents i (f i)) ∧ ∀ c : Code 4, ∃! i, Nonempty (Iso (gr c) (gr (f i))) := by sorry
end Kemeny.Census
end ExhaustSource
