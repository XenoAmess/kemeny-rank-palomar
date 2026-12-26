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
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Ring.Finset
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
noncomputable section RowNamesSource
namespace Kemeny.Roster
open Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
/-- Identifier, ordered list of tails and lower vector. -/
abbrev Label := Nat × List Nat × List Nat
/-- Row labels with the certified normalization. -/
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
/-- Discard the lower vector. -/
def project (d : Label) := (d.1,d.2.1)
/-- Fix the four leading rows to their explicitly displayed data. -/
def pin (r : Row) :=
  if r.tag == row000.tag then row000 else
  if r.tag == row001.tag then row001 else
  if r.tag == row003.tag then row003 else
  if r.tag == row004.tag then row004 else
  r
/-- Joint certification of a row, witness, label and lower vector. -/
def Included (r : Row) (w : Witness) : Prop :=
  (r.tag,w.tails,r.b) ∈ labels ∧ pin r = r ∧ check r = true ∧
    checkMatrix r w = true ∧ shortMax r = true ∧ shortMin r = true
end Kemeny.Roster
end RowNamesSource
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
noncomputable section TableAuditSource
namespace Kemeny.TableAudit
open Bounds Roster
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
/-- Recurrence for distributing n indistinguishable units among k slots. -/
def ways : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | k+1, n => ((List.range (n+1)).map (fun i => ways k (n-i))).sum
theorem counts (b : List ℕ) (n : ℕ) : (allocations b n).length = ways b.length n := by sorry
theorem pascal (k n : ℕ) : ways (k+1) (n+1) = ways k (n+1) + ways (k+1) n := by sorry
theorem binomial (k n : ℕ) : ways (k+1) n = (k+n).choose k := by sorry
/-- Factorial evaluation of the weak composition count. -/
def fastWays (k n : ℕ) :=
  if k = 0 then (if n = 0 then 1 else 0)
  else (k-1+n).factorial / ((k-1).factorial * n.factorial)
theorem fast (k n : ℕ) : fastWays k n = ways k n := by sorry
/-- Vectors enumerated at a given size, empty below the baseline. -/
def tested (b : List ℕ) (m : ℕ) :=
  if b.sum ≤ m then allocations b (m-b.sum) else []
/-- Number of evaluations across the full roster. -/
def trials (m : ℕ) := (labels.map fun a =>
  if a.2.2.sum ≤ m then fastWays a.2.2.length (m-a.2.2.sum) else 0).sum
theorem trials_eq (m : ℕ) : trials m = (labels.map fun a => (tested a.2.2 m).length).sum := by sorry
/-- Trial counts from eight through fifteen edges. -/
def trialList := (List.range 8).map fun i => trials (8+i)
theorem trial_totals : trialList = [2,24,142,590,1960,5556,13973,31989] ∧ trialList.sum = 54236 := by sorry
/-- Number of distinct dart tails. -/
def vertices (a : Label) := a.2.1.toFinset.card
theorem sizes : ((List.range 6).map fun i => (labels.filter fun a => vertices a == i+1).length) = [1,7,20,36,30,17] ∧ ((labels.filter fun a => a.1 != 1000112132234354455 && a.1 != 10001121422333444 && a.1 != 1000112122334354455 && a.1 != 100021113222333 && a.1 != 10004111422243334).length = 106) := by sorry
/-- Kemeny values from the table of maximizing numerators. -/
def kValues := maxima.map fun a => ((a.2.1 : ℚ)/a.2.2.1)/(2*a.1)-1/2
theorem printed_values : kValues = [14089/960,1337/78,835/38,5210/209,1585/57, 769/24,6893/196,401/10] := by sorry
end Kemeny.TableAudit
end TableAuditSource
noncomputable section PairAuditSource
namespace Kemeny.TableAudit
open Bounds Roster Four
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
/-- Degrees of the prescribed vertices in order. -/
def degreeList (a : Label) :=
  (List.range (vertices a)).map fun i => a.2.1.count i
/-- Consecutive tail entries paired into unoriented edges. -/
def pairs (ts : List ℕ) := (List.range (ts.length/2)).map fun i =>
  (readAt ts (2*i), readAt ts (2*i+1))
/-- Multiplicity matrix counting loops once. -/
def multiplicities (a : Label) := (List.range (vertices a)).map fun i =>
  (List.range (vertices a)).map fun j => (pairs a.2.1).count (min i j,max i j)
/-- Injective partial vertex assignments preserving degrees, loops and all entries. -/
def partialMaps (d : List ℕ) (w : List (List ℕ)) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => (partialMaps d w k).flatMap fun p =>
    ((List.range d.length).filter fun j =>
      !(p.contains j) && readAt d k == readAt d j && entry w k k == entry w j j &&
        (List.range k).all fun i => entry w i k == entry w (readAt p i) j).map fun j => p ++ [j]
/-- Number of full vertex automorphisms. -/
def aut (a : Label) := (partialMaps (degreeList a) (multiplicities a) (vertices a)).length
/-- Product of factorials of multiplicities in a list. -/
def repeats {α : Type} [BEq α] (x : List α) :=
  (x.eraseDups.map fun i => (x.count i).factorial).prod
/-- Numerator and denominator for the labeled half-edge count. -/
def factors (a : Label) : ℕ × ℕ :=
  let e := pairs a.2.1
  let d := degreeList a
  ((d.map Nat.factorial).prod * repeats d,
    aut a * 2^(e.filter fun t => t.1 == t.2).length * repeats e)
/-- Nonzero denominator and exact divisibility. -/
def audited (a : Label) :=
  let t := factors a
  decide (0 < t.2) && t.1 % t.2 == 0
/-- Number of labeled pairings contributed by one isomorphism type. -/
def contribution (a : Label) := (factors a).1 / (factors a).2
/-- Pairings before restricting to the connected case. -/
def unrestricted (d : List ℕ) :=
  if d.sum % 2 = 0 then ((List.range (d.sum/2)).map fun i => 2*i+1).prod else 0
/-- Recurrence splitting off the distinguished component with a depth bound. -/
def connectedCount : ℕ → List ℕ → ℕ
  | 0, d => unrestricted d
  | _+1, [] => 1
  | k+1, v::d =>
    unrestricted (v::d) -
      ((d.sublists.filter fun a => a.length < d.length).map fun a =>
        connectedCount k (v::a) * unrestricted (a.foldl List.erase d)).sum
/-- Nondecreasing degree sequences for rank four. -/
def distributions := [[8],[3,7],[4,6],[5,5],[3,3,6],[3,4,5],[4,4,4],[3,3,3,5],
  [3,3,4,4],[3,3,3,3,4],[3,3,3,3,3,3]]
/-- Connected pairing counts in degree-sequence order. -/
def numbers := [105,945,900,945,10170,10080,9504,130410,128160,1914840,32221800]
/-- Sum of contributions of the cores with prescribed degrees. -/
def subtotal (d : List ℕ) :=
  ((labels.filter fun a => degreeList a == d).map contribution).sum
theorem recurrence_check : distributions.map (fun d => connectedCount d.length d) = numbers := by sorry
theorem divisions : labels.all audited = true ∧ (labels.all fun a => distributions.contains (degreeList a)) = true := by sorry
theorem pairing_check : distributions.map subtotal = numbers := by sorry
end Kemeny.TableAudit
end PairAuditSource
noncomputable section PeriodCheckSource
namespace Kemeny.Period
open Four Bounds CoreCode Strand
/-- List of candidate rows with inverse witnesses. -/
abbrev Rows := List (Row × Witness)
/-- Tags and dart tails for the finite enumeration. -/
def marks (a : Rows) := a.map fun x => (x.1.tag,x.2.tails)
/-- Scaled simplex support, normalization, leading and linear coefficients. -/
def shapeOK (r : Row) :=
  let n := r.b.length
  let hp := mulRow r r.p
  0 < r.denom && 0 < r.p.sum && r.p.length == n && r.h.length == n &&
    r.h.all (fun y => y.length == n) && hp.all (fun v => v ≤ r.c) &&
    Bounds.dot hp r.p == r.c*r.p.sum &&
    r.t+2*Bounds.dot hp r.b == 2*r.c*r.b.sum
/-- Common denominator, seed losses in every residue, attained budget and radius. -/
def prefixOK (r : Row) (L U W J : ℕ) :=
  let D := r.denom * L
  let z := (List.range L).map fun i =>
    let y := r.b.modify 0 (· + i)
    let m := r.b.sum + i
    (r.c*m*m, r.t*m + L * quad r y)
  0 < L && 0 < W && L == r.p.sum && readAt r.p 0 == 1 &&
    r.p.all (· ≤ 1) && 3*U < W*J^2 && W*(J-1)^2 ≤ 3*U &&
    z.all (fun t => t.2 ≤ t.1 && (t.1-t.2)*W ≤ U*D) &&
    z.any (fun t => (t.1-t.2)*W == U*D)
/-- Baseline, strict penalty and positive-slope cutoff tests. -/
def activeOK (r : Row) (M U W J : ℕ) :=
  let L := r.p.sum
  r.b.sum ≤ M && (List.range r.b.length).all fun i =>
    let g := 2*(r.c - readAt (mulRow r r.p) i)
    (g == 0 || U*r.denom*L < W*M*g) &&
    (readAt r.p i == 0 || (readAt r.b i + J)*L ≤ M*readAt r.p i)
/-- Nonnegative leading difference and strict derivative and budget inequalities. -/
def clears (r s : Row) (M U W : ℕ) :=
  let D := r.denom * r.p.sum
  let E := s.denom * s.p.sum
  let a := r.c*E - s.c*D
  s.c*D ≤ r.c*E && r.t*E < 2*a*M+s.t*D &&
    U*D*E + W*r.t*E*M < W*(a*M+s.t*D)*M
/-- All leading and competing row tests at the proposed threshold. -/
def test (r : Row) (xs : Rows) (M U W J : ℕ) :=
  activeOK r M U W J && xs.all (fun e => clears r e.1 M U W)
/-- Matrix, graph size and support checks for every row. -/
def verified (k : ℕ) (xs : Rows) :=
  ∀ e ∈ xs, checkMatrix e.1 e.2 = true ∧ shapeOK e.1 = true ∧
    e.2.tails.toFinset.card + k = e.1.b.length+1 ∧ e.1.b.length ≤ 3*k-3
/-- Every code at this rank has a representative in the list. -/
def full (k : ℕ) (xs : Rows) :=
  ∀ c : Code k, ∃ e ∈ xs, Nonempty (Iso (gr c) (model e.1 e.2))
/-- Witnesses for the reported period and first passing cutoff with zero tolerance. -/
def result (k L M U W J : ℕ) :=
  ∃ (r : Row) (w : Witness) (xs : Rows),
    verified k ((r,w)::xs) ∧ full k ((r,w)::xs) ∧
      prefixOK r L U W J = true ∧ test r xs M U W J = true ∧
      test r xs (M-1) U W J = false
theorem represents {k : ℕ} {r : Row} {w : Witness} (hw : checkMatrix r w = true) (hv : w.tails.toFinset.card + k = r.b.length+1) (hm : r.b.length ≤ 3*k-3) : ∃ c : Code k, Nonempty (Iso (model r w) (gr c)) := by sorry
theorem rising {r s : Row} {M m U W : ℕ} (h : clears r s M U W = true) (hm : M ≤ m) : clears r s m U W = true := by sorry
end Kemeny.Period
end PeriodCheckSource
noncomputable section PeriodDataSource
namespace Kemeny.Period
theorem threshold2 : result 2 2 10 1 1 2 := by sorry
theorem threshold3 : result 3 3 26 67 9 5 := by sorry
theorem threshold4 : result 4 4 553 21 1 8 := by sorry
end Kemeny.Period
end PeriodDataSource
noncomputable section PeriodProofSource
namespace Kemeny.Period
open Four Bounds
variable {r : Row} {L M U W J : ℕ} {xs : Rows}
theorem next {m : ℕ} (ht : test r xs M U W J = true) (hm : M ≤ m) : test r xs m U W J = true := by sorry
theorem least (ht : test r xs M U W J = true) (hf : test r xs (M-1) U W J = false) (m : ℕ) : test r xs m U W J = true ↔ M ≤ m := by sorry
theorem least_period (h : prefixOK r L U W J = true) (n : ℕ) : (∀ p ∈ r.p, r.p.sum ∣ n * p) ↔ L ∣ n := by sorry
theorem certificate {k : ℕ} (h : result k L M U W J) : ∃ r w xs, verified k ((r,w)::xs) ∧ full k ((r,w)::xs) ∧ prefixOK r L U W J = true ∧ (∀ n, (∀ p ∈ r.p, r.p.sum ∣ n * p) ↔ L ∣ n) ∧ (∀ m, test r xs m U W J = true ↔ M ≤ m) := by sorry
end Kemeny.Period
end PeriodProofSource
