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
theorem split (p : Path G a n b) (k : ℕ) (h : k ≤ n) : ∃ c, Path G a k c ∧ Path G c (n-k) b := by sorry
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
theorem backwards (a : Start G) : last hd (back hd a) = G.rev a.val ∧ depth hd (back hd a) = depth hd a := by sorry
theorem back_invol : Function.Involutive (back hd) := by sorry
/-- Compressed graph with the original vertex labels. -/
def core : DartGraph (Start G) V where
  tail a := G.tail a.val
  rev := ⟨back hd,back hd,back_invol hd,back_invol hd⟩
  invol := back_invol hd
  fixedFree a h := by
    have he : G.rev (last hd a) = a.val := congrArg Subtype.val h
    exact (ends hd a).1.no_flip (by rw [← he,G.invol])
/-- Ordered positions on directed strands. -/
abbrev Pos := Σ a : Start G, Fin (depth hd a + 1)
/-- Original dart in a given position. -/
def pos (s : Pos hd) : D :=
  ((ends hd s.1).1.split s.2.val (Nat.le_of_lt_succ s.2.isLt)).choose
theorem pos_inj : Function.Injective (pos hd) := by sorry
theorem pos_surj (hc : G.Connected) (u : Start G) : Function.Surjective (pos hd) := by sorry
/-- The strand decomposition as a bijection. -/
def index (hc : G.Connected) (u : Start G) : Pos hd ≃ D :=
  Equiv.ofBijective (pos hd) ⟨pos_inj hd,pos_surj hd hc u⟩
theorem flip (s : Pos hd) : pos hd ⟨back hd s.1,⟨depth hd s.1 - s.2.val, by rw [(backwards hd s.1).2]; exact Nat.lt_succ_of_le (Nat.sub_le _ _)⟩⟩ = G.rev (pos hd s) := by sorry
theorem core_min : (core hd).MinThree := by sorry
/-- The set of branch vertices. -/
def vertices [Fintype V] (G : DartGraph D V) := Finset.univ.filter (fun v => 3 ≤ G.degree v)
end Kemeny.Strand
end CompressSource

noncomputable section WalkStrandSource
namespace Kemeny.Strand
open DartGraph FirstHit
variable {D V : Type*} [Fintype D] [DecidableEq V] {G : DartGraph D V}
variable (hd : MinTwo G)
variable [DecidableEq D]
theorem kernel_positions (s t : Pos hd) : G.kernel (pos hd s) (pos hd t) = ((core hd).expansion (core_min hd) (fun a => depth hd a + 1) (fun _ => Nat.succ_pos _)).transition s t := by sorry
end Kemeny.Strand
end WalkStrandSource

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
theorem simple_iff (hc : G.Connected) (u : Start G) : Simple G ↔ Legal (core hd) (depth hd) := by sorry
end Kemeny.Strand
end LegalStrandSource

noncomputable section StrandIsoSource
namespace Kemeny.Strand
/-- A dart bijection preserving reversal and the tail partition. -/
structure Iso {D V F W : Type*} (G : DartGraph D V) (H : DartGraph F W) where
  toDart : D ≃ F
  rev : ∀ d, toDart (G.rev d) = H.rev (toDart d)
  tails : ∀ i j, G.tail i = G.tail j ↔ H.tail (toDart i) = H.tail (toDart j)
variable {D V F W : Type*} {G : DartGraph D V} {H : DartGraph F W}
  [Fintype D] [Fintype F] [DecidableEq V] [DecidableEq W]
namespace Iso
variable (φ : Iso G H)
theorem degree (d : D) : G.degree (G.tail d) = H.degree (H.tail (φ.toDart d)) := by sorry
theorem branch_iff (i : D) : branch G i ↔ branch H (φ.toDart i) := by sorry
/-- The map on branch darts. -/
def restrict := φ.toDart.subtypeEquiv φ.branch_iff
variable (hd : MinTwo G) (he : MinTwo H)
theorem terminal (a : Start G) : last he (φ.restrict a) = φ.toDart (last hd a) ∧ depth he (φ.restrict a) = depth hd a := by sorry
/-- Induced isomorphism of compressed graphs. -/
def compress : Iso (core hd) (core he) where
  toDart := φ.restrict
  rev a := by
    apply Subtype.ext
    change φ.toDart (G.rev (last hd a)) = H.rev (last he (φ.restrict a))
    rw [φ.rev,(φ.terminal hd he a).1]
  tails i j := φ.tails i.val j.val
end Iso
variable {hd : MinTwo G} {he : MinTwo H}
variable (φ : Iso (core hd) (core he)) (h : ∀ i, depth he (φ.toDart i) = depth hd i)
/-- Transfer each position to the corresponding strand. -/
def shiftPos : Pos hd ≃ Pos he :=
  Equiv.sigmaCongr φ.toDart (fun a => finCongr (congrArg Nat.succ (h a).symm))
/-- Opposite position on the reverse strand. -/
def bar (s : Pos hd) : Pos hd :=
  ⟨back hd s.1,⟨depth hd s.1 - s.2.val, by rw [(backwards hd s.1).2]; exact Nat.lt_succ_of_le (Nat.sub_le _ _)⟩⟩
theorem shift_bar (s : Pos hd) : shiftPos φ h (bar s) = bar (shiftPos φ h s) := by sorry
theorem shift_tail (s t : Pos hd) : G.tail (pos hd s) = G.tail (pos hd t) ↔ H.tail (pos he (shiftPos φ h s)) = H.tail (pos he (shiftPos φ h t)) := by sorry
variable (gc : G.Connected) (hc : H.Connected) (a : Start G)
/-- Transport darts along matched strands. -/
def liftDarts := ((index hd gc a).symm.trans (shiftPos φ h)).trans
  (index he hc (φ.toDart a))
theorem lift_pos (s : Pos hd) : liftDarts φ h gc hc a (pos hd s) = pos he (shiftPos φ h s) := by sorry
/-- Lift an isomorphism that preserves lengths. -/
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
end Kemeny.Strand
end StrandIsoSource

noncomputable section SubdivideSource
namespace Kemeny.Subdivide
open Strand DartGraph
variable {A V : Type*} (C : DartGraph A V) (l : A → ℕ)
  (hl : ∀ a, l (C.rev a) = l a)
/-- A directed edge of the subdivision. -/
abbrev Site := Σ a, Fin (l a + 1)
/-- First position on an oriented edge. -/
def start (a : A) : Site l := ⟨a,0⟩
/-- Last position on an oriented edge. -/
def finish (a : A) : Site l := ⟨a,Fin.last (l a)⟩
variable {C l}
theorem ext {s t : Site l} (a : s.1 = t.1) (b : s.2.val = t.2.val) : s = t := by sorry
/-- Reversal on subdivision darts. -/
def flipSite (s : Site l) : Site l :=
  ⟨C.rev s.1,⟨l s.1 - s.2.val,by rw [hl]; exact Nat.lt_succ_of_le (Nat.sub_le _ _)⟩⟩
theorem flip_invol : Function.Involutive (flipSite hl) := by sorry
/-- The other outgoing dart at an interior vertex, fixing initial darts. -/
def twin (s : Site l) : Site l :=
  if h : s.2.val = 0 then s else
    ⟨C.rev s.1,⟨l s.1 + 1 - s.2.val,by rw [hl]; exact Nat.sub_lt (Nat.succ_pos _) (Nat.pos_of_ne_zero h)⟩⟩
variable [DecidableEq A]
/-- A branch label or an unordered pair of interior darts. -/
def label (s : Site l) : V ⊕ Finset (Site l) :=
  if s.2.val = 0 then .inl (C.tail s.1) else .inr {s,twin hl s}
/-- Subdivision on the set of used vertex labels. -/
def graph : DartGraph (Site l) (Set.range (label hl)) where
  tail s := ⟨label hl s,s,rfl⟩
  rev := ⟨flipSite hl,flipSite hl,flip_invol hl,flip_invol hl⟩
  invol := flip_invol hl
  fixedFree s h := C.fixedFree s.1 (congrArg Sigma.fst h)
theorem tails_start (a b : A) : (graph hl).tail (start l a) = (graph hl).tail (start l b) ↔ C.tail a = C.tail b := by sorry
variable [Fintype A] [DecidableEq V]
theorem inner_degree {s : Site l} (h : s.2.val ≠ 0) : (graph hl).degree ((graph hl).tail s) = 2 := by sorry
theorem outer_degree (a : A) : (graph hl).degree ((graph hl).tail (start l a)) = C.degree (C.tail a) := by sorry
variable (h3 : C.MinThree)
include h3 in
theorem min_two : MinTwo (graph hl) := by sorry
/-- Initial sites correspond to the branch darts. -/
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
theorem rev_finish (a : A) : (graph hl).rev (finish l a) = start l (C.rev a) := by sorry
theorem recover (a : A) : last (min_two hl h3) (starts hl h3 a) = finish l a ∧ depth (min_two hl h3) (starts hl h3 a) = l a := by sorry
/-- The canonical isomorphism with the recovered core. -/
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
/-- Ordinary vertex reachability, allowing a path of length zero. -/
def route (G : DartGraph D V) := Relation.ReflTransGen
    (fun v w => ∃ k, G.tail k = v ∧ G.tail (G.rev k) = w)
variable [Fintype D] [DecidableEq V]
variable [DecidableEq D] {l : D → ℕ} (hl : ∀ a, l (G.rev a) = l a)
variable (h3 : G.MinThree)
end Kemeny.Subdivide
end RoundTripSource

noncomputable section PairEdgesSource
namespace Kemeny.PairEdges
open Strand DartGraph
variable {D V : Type*} (G : DartGraph D V) [Fintype D]
/-- An auxiliary total ordering of the darts. -/
def rank (i : D) := (Fintype.equivFin D) i
/-- The first member of each reversal pair. -/
def chosen (d : D) := rank d < rank (G.rev d)
instance : DecidablePred (chosen G) := fun d =>
  inferInstanceAs (Decidable (rank d < rank (G.rev d)))
/-- The unoriented edges indexed by their chosen dart. -/
abbrev Edge := {a // chosen G a}
theorem complement (a : D) : chosen G (G.rev a) ↔ ¬ chosen G a := by sorry
/-- Choose the indicated orientation of an edge. -/
def pick (d : Edge G × Bool) := if d.2 then G.rev d.1.val else d.1.val
/-- The two orientations together give exactly the original darts. -/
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
/-- The same multigraph indexed by edge and orientation. -/
def pairGraph : DartGraph (Edge G × Bool) V where
  tail d := G.tail (paired G d)
  rev := Equiv.prodCongr (Equiv.refl _) (⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩ : Bool ≃ Bool)
  invol := by rintro ⟨d,b⟩; cases b <;> rfl
  fixedFree := by rintro ⟨d,b⟩ h; cases b <;> cases h
/-- The canonical isomorphism forgetting the auxiliary indexing. -/
def pairIso : Iso (pairGraph G) G where
  toDart := paired G
  tails _ _ := Iff.rfl
  rev := by
    rintro ⟨a,b⟩
    cases b
    · rfl
    · exact (G.invol a.val).symm
variable [DecidableEq V]
end Kemeny.PairEdges
end PairEdgesSource

noncomputable section RankCountSource
namespace Kemeny.Strand
open DartGraph
variable {D V E W : Type*} [Fintype D] [Fintype V] [DecidableEq V]
  [Fintype E] [Fintype W] [DecidableEq W]
  {G : DartGraph D V} {H : DartGraph E W}
open Subdivide
variable [DecidableEq D] {l : D → ℕ} (hl : ∀ a, l (G.rev a) = l a)
end Kemeny.Strand
end RankCountSource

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
variable (E : Expansion A) (φ : E.State ≃ D)
  (hp : ∀ i j, G.kernel (φ i) (φ j) = E.transition i j)
include hp in
theorem survival (t s : E.State) (k : ℕ) : avoid G (φ t) k (φ s) = E.chain.survival t k s := by sorry
include hp in
theorem value_eq (s : E.State) : value G (φ s) = E.kemeny s := by sorry
variable [DecidableEq W] {G} {C : DartGraph A W}
theorem kernel_iso (ψ : Iso C G) (i j : A) : G.kernel (ψ.toDart i) (ψ.toDart j) = C.kernel i j := by sorry
variable {hd : MinTwo G} (ψ : Iso C (core hd))
  (hx : ∀ i, E.x i = depth hd (ψ.toDart i) + 1)
  (hP : ∀ i j, E.P i j = C.kernel i j)
/-- Match each state with the position on its corresponding strand. -/
def reindex : E.State ≃ Pos hd :=
  Equiv.sigmaCongr ψ.toDart (fun i => finCongr (hx i))
include hx hP in
theorem represent (s t : E.State) : G.kernel (pos hd (reindex E ψ hx s)) (pos hd (reindex E ψ hx t)) = E.transition s t := by sorry
include hx hP in
theorem realizes (hc : G.Connected) (a : A) : ∃ f : E.State ≃ D, ∀ s, value G (f s) = E.kemeny s := by sorry
end Kemeny.GraphK
end GraphKSource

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

noncomputable section CoreOptSource
namespace Kemeny
open Doubling Offsets Support
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [DecidableEq V]
variable (G : DartGraph (Dart ι) V) (hd : G.MinThree) (hc : G.Connected)
/-- The expansion with unit length on every dart. -/
def unitExpansion := G.expansion hd (fun _ => 1) (fun _ => Nat.one_pos)
end Kemeny
end CoreOptSource

noncomputable section RealizeSource
namespace Kemeny.GraphK
open FirstHit Strand DartGraph Doubling Offsets Subdivide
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
omit [Fintype ι] [DecidableEq ι] [DecidableEq V] in
include hr in
theorem dep_symm (l : ι → ℤ) (d) : dep l (C.rev d) = dep l d := by sorry
/-- Original strand lengths after indexing the core by edge and orientation. -/
def lengths (i : ι) : ℤ := depth hd (ψ.toDart (i,false)) + (1 : ℤ)
omit [Fintype ι] [DecidableEq ι] [DecidableEq V] [DecidableEq D] in
theorem length_pos (i : ι) : 0 < lengths ψ i := by sorry
omit [Fintype ι] [DecidableEq ι] [DecidableEq V] [DecidableEq D] in
include hr in
theorem dart_length (d : Dart ι) : (lengths ψ d.1).toNat = depth hd (ψ.toDart d) + 1 := by sorry
omit [Fintype ι] [DecidableEq ι] [DecidableEq V] [DecidableEq D] in
include hr in
theorem original_legal (hs : Simple G) : Legal C (dep (lengths ψ)) := by sorry
omit [DecidableEq ι] [DecidableEq V] [DecidableEq D] in
include hr in
theorem length_sum (hc : G.Connected) (e : ι) {m : ℕ} (hm : Fintype.card D = 2*m) : ∑ i, lengths ψ i = (m : ℤ) := by sorry
variable [Fintype V] [Fintype W] (h3 : C.MinThree) (cc : C.Connected)
variable {b l : ι → ℤ} {m : ℕ} (hb : ∀ i, 0 < b i)
include hr cc in
theorem compare (hg : G.Connected) (hm : Fintype.card D = 2*m) (best : Best G) (e : ι) (hL : admissible b m (lengths ψ)) (hl : admissible b m l) (leg : Legal C (dep l)) (i : (stretch (unitExpansion C h3) hb hl).State) (j : (stretch (unitExpansion C h3) hb hL).State) : (stretch (unitExpansion C h3) hb hl).kemeny i ≤ (stretch (unitExpansion C h3) hb hL).kemeny j := by sorry
end Kemeny.GraphK
end RealizeSource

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
end Kemeny.Doubling
end BridgeSource

noncomputable section GraphBridgeSource
namespace Kemeny.GraphK
open Strand Doubling Offsets PairEdges
variable {ι V : Type} {C : DartGraph (Dart ι) V}
  (hr : ∀ d, (C.rev d).1 = d.1) {e : ι} (he : Bridge C e)
include hr he in
theorem alone {i : Dart ι} (hi : i.1 = e) : C.tail i ≠ C.tail (C.rev i) ∧ ∀ j, C.tail i = C.tail j → C.tail (C.rev i) = C.tail (C.rev j) → i = j := by sorry
include hr he in
theorem bridge_legal {l t : ι → ℤ} (leg : Legal C (dep l)) (ht : ∀ i, i ≠ e → l i ≤ t i) : Legal C (dep t) := by sorry
variable {D : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  {G : DartGraph D V} (hd : MinTwo G)
theorem graph_bridge (hc : G.Connected) (hs : Simple G) (opt : Best G) {m : ℕ} (hm : Fintype.card D = 2*m) (u : Edge (core hd)) (hu : Bridge (pairGraph (core hd)) u) : depth hd u.val = 0 := by sorry
end Kemeny.GraphK
end GraphBridgeSource
