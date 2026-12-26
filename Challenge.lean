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
noncomputable section SmallProofSource
namespace Kemeny.Four
open Bounds
/-- Lengths satisfying the coordinate bounds in a fixed order. -/
def covers (b x : List ℕ) :=
  x.length = b.length ∧ ∀ i < b.length, readAt b i ≤ readAt x i
variable {r : Row} {w : Witness} {x : List ℕ}
end Kemeny.Four
end SmallProofSource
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
end Kemeny.Four
end CheckedRowsSource
noncomputable section RosterSource
namespace Kemeny.Roster
open Four Bounds
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem projects : labels.map project = ids := by sorry
theorem uniqueTags : (labels.map Prod.fst).Nodup := by sorry
/-- A complete checked row for this label exists. -/
def Occurs (d : Label) := ∃ (r : Row) (w : Witness), (r.tag,w.tails,r.b) = d ∧
  pin r = r ∧ check r = true ∧ checkMatrix r w = true ∧
  (shortMax r && shortMin r) = true
theorem occurs : ∀ d ∈ labels, Occurs d := by sorry
theorem select (d : Label) (hd : d ∈ labels) : ∃ r w, Included r w ∧ (r.tag,w.tails,r.b) = d := by sorry
theorem same {r s : Row} {u v : Witness} (hu : Included r u) (hv : Included s v) (e : r.tag = s.tag) : u.tails = v.tails ∧ r.b = s.b := by sorry
end Kemeny.Roster
end RosterSource
noncomputable section TotalRowsSource
namespace Kemeny.Roster
open Four Bounds CoreCode Strand
theorem from_code (c : Code 4) : ∃ r w, Included r w ∧ Nonempty (Iso (model r w) (gr c)) := by sorry
theorem to_code {r : Row} {w : Witness} (h : Included r w) : ∃ c : Code 4, Nonempty (Iso (model r w) (gr c)) := by sorry
theorem different {r s : Row} {u v : Witness} (hu : Included r u) (hv : Included s v) (φ : Iso (model r u) (model s v)) : r.tag = s.tag := by sorry
end Kemeny.Roster
end TotalRowsSource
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
noncomputable section RealizeSource
namespace Kemeny.GraphK
open FirstHit Strand DartGraph Doubling Offsets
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
/-- Original strand lengths after indexing the core by edge and orientation. -/
def lengths (i : ι) : ℤ := depth hd (ψ.toDart (i,false)) + (1 : ℤ)
variable [Fintype V] [Fintype W] (h3 : C.MinThree) (cc : C.Connected)
variable {b l : ι → ℤ} {m : ℕ} (hb : ∀ i, 0 < b i)
end Kemeny.GraphK
end RealizeSource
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
end Parallel
end Kemeny.Orbit
end OrbitSource
noncomputable section ProfileSource
namespace Kemeny.Profile
open Strand CoreCode GraphK Doubling Offsets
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
variable {D W : Type} [Fintype D] [DecidableEq W] {G : DartGraph D W} {hd : MinTwo G}
end Kemeny.Profile
end ProfileSource
noncomputable section RowBoundsSource
namespace Kemeny.RowBounds
open Four Bounds Profile Strand CoreCode Doubling
variable {r : Row} {w : Witness}
/-- Lower bound at a strand index. -/
def B (r : Row) (i : E r) : ℤ := readAt r.b i.val
/-- Test whether the same endpoints appeared earlier. -/
def earlier (r : Row) (w : Witness) (i : E r) :=
  (List.range i.val).any fun j => readAt w.tails (2*j) == readAt w.tails (2*i.val) &&
    readAt w.tails (2*j+1) == readAt w.tails (2*i.val+1)
/-- Endpoint map of a row. -/
abbrev tail (r : Row) (w : Witness) := (model r w).tail
theorem spec (hw : checkMatrix r w = true) (i : E r) : tail r w (i,false) ≤ tail r w (i,true) ∧ B r i = if tail r w (i,false) = tail r w (i,true) then 3 else if earlier r w i then 2 else 1 := by sorry
theorem pos (hw : checkMatrix r w = true) (i : E r) : 0 < B r i := by sorry
/-- Strands in a parallel class. -/
def members (r : Row) (w : Witness) (a : ClassOf (tail r w)) :=
  Finset.univ.filter fun i => cls (tail r w) i = a
theorem inhabited (a : ClassOf (tail r w)) : (members r w a).Nonempty := by sorry
/-- Least index in a parallel class. -/
def first (r : Row) (w : Witness) (a : ClassOf (tail r w)) :=
  (members r w a).min' (inhabited a)
theorem first_spec (a : ClassOf (tail r w)) : cls (tail r w) (first r w a) = a := by sorry
theorem prior (hw : checkMatrix r w = true) (i : E r) : earlier r w i = true ↔ i ≠ first r w (cls (tail r w) i) := by sorry
theorem lower (hw : checkMatrix r w = true) (l : E r → ℤ) : (∀ i, B r i ≤ l i) ↔ Orbit.normalized (cls (tail r w)) (loopClass (tail r w)) (first r w) (fun i => (l i).toNat) ∧ (∀ i, 0 < l i) := by sorry
end Kemeny.RowBounds
end RowBoundsSource
noncomputable section CatalogSource
namespace Kemeny.Catalog
open GraphK
variable {D V : Type} [Fintype D] [DecidableEq D] [DecidableEq V] {G : DartGraph D V}
/-- Numerator obtained directly from the original graph walk. -/
def num (G : DartGraph D V) (m : ℕ) (s : D) : ℝ := 2 * m * (value G s + 1/2)
end Kemeny.Catalog
end CatalogSource
noncomputable section RowGraphSource
namespace Kemeny.RowGraph
open Bounds Four CoreCode RowBounds Strand GraphK Doubling Offsets Profile FirstHit
variable {r : Row} {w : Witness} {m : ℕ}
variable {D V : Type} [Fintype D] [DecidableEq D] [DecidableEq V] {G : DartGraph D V}
  {hd : MinTwo G} (hw : checkMatrix r w = true)
/-- Quadratic score at integer lengths. -/
def value (r : Row) (w : Witness) (l : E r → ℤ) : ℝ := form (table r w) (liftInt l)
include hw
theorem nonempty : Nonempty (E r) := by sorry
omit [DecidableEq D] in
theorem normalize (ψ : Iso (model r w) (core hd)) (hs : Simple G) (hc : G.Connected) (hm : Fintype.card D = 2*m) : ∃ φ : Iso (model r w) (core hd), admissible (B r) m (lengths φ) := by sorry
theorem compute (hc : G.Connected) (φ : Iso (model r w) (core hd)) (h : admissible (B r) m (lengths φ)) (s : D) : Catalog.num G m s = value r w (lengths φ) := by sorry
set_option synthInstance.maxSize 512 in
theorem expand {c : Code 4} (ρ : Iso (model r w) (gr c)) (l : E r → ℤ) (h : admissible (B r) m l) : ∃ (D V : Type) (_f : Fintype D) (_v : Fintype V) (_d : DecidableEq D) (_u : DecidableEq V) (G : DartGraph D V) (hd : MinTwo G) (ψ : Iso (model r w) (core hd)), G.Connected ∧ Simple G ∧ Fintype.card D = 2*m ∧ m+1 = Fintype.card V + 4 ∧ lengths ψ = l ∧ (∀ i, Catalog.num G m i = value r w l) := by sorry
end Kemeny.RowGraph
end RowGraphSource
noncomputable section RowListSource
namespace Kemeny.RowList
open Bounds Four RowBounds Offsets
variable {r : Row} {w : Witness} {m : ℕ} {l : E r → ℤ}
/-- Record lengths in increasing index order. -/
def pack (r : Row) (l : E r → ℤ) : List ℕ := List.ofFn fun i => (l i).toNat
/-- Read a list of natural lengths as integer coordinates. -/
def unpack (r : Row) (x : List ℕ) (i : E r) : ℤ := readAt x i.val
theorem len (l : E r → ℤ) : (pack r l).length = r.b.length := by sorry
theorem coord (l : E r → ℤ) (i : E r) : readAt (pack r l) i.val = (l i).toNat := by sorry
theorem total (x : List ℕ) (hx : x.length = r.b.length) : ∑ i, unpack r x i = (x.sum : ℤ) := by sorry
theorem recover {x : List ℕ} (h : x.length = r.b.length) : pack r (unpack r x) = x := by sorry
theorem pack_inv (hw : checkMatrix r w = true) (h : admissible (B r) m l) : unpack r (pack r l) = l := by sorry
theorem legal_iff (x : List ℕ) (hx : x.length = r.b.length) : admissible (B r) m (unpack r x) ↔ covers r.b x ∧ x.sum = m := by sorry
theorem feasible (hw : checkMatrix r w = true) (h : admissible (B r) m l) : covers r.b (pack r l) ∧ (pack r l).sum = m := by sorry
theorem lift (x : List ℕ) : liftInt (unpack r x) = valAt r x := by sorry
theorem scaled (h : check r = true) (hw : checkMatrix r w = true) (hl : admissible (B r) m l) : (r.denom : ℝ)*form (table r w) (liftInt l) = quad r (pack r l) := by sorry
end Kemeny.RowList
end RowListSource
noncomputable section RowIsoSource
namespace Kemeny.RowIso
open Four Bounds CoreCode Strand GraphK Doubling
variable {r s : Row} {u v : Witness}
/-- An isomorphism of paired cores preserving all lengths. -/
def Same (r : Row) (u : Witness) (s : Row) (v : Witness) (x : E r → ℤ) (y : E s → ℤ) :=
  ∃ φ : Iso (model r u) (model s v), ∀ a, x a.1 = y (φ.toDart a).1
theorem classes {D V F W : Type} [Fintype D] [Fintype F] [DecidableEq V] [DecidableEq W] {G : DartGraph D V} {H : DartGraph F W} {hd : MinTwo G} {he : MinTwo H} (p : Iso (model r u) (core hd)) (q : Iso (model s v) (core he)) (hg : G.Connected) (hh : H.Connected) (e : E r) : Nonempty (Iso G H) ↔ Same r u s v (lengths p) (lengths q) := by sorry
end Kemeny.RowIso
end RowIsoSource
noncomputable section RowTransferSource
namespace Kemeny.Roster
open Four Bounds Strand GraphK CoreCode RowBounds Offsets
variable {m : ℕ} {D V : Type} [Fintype D] [DecidableEq D] [DecidableEq V]
  {G : DartGraph D V}
theorem represent [Fintype V] (hd : MinTwo G) (hc : G.Connected) (hs : Simple G) (hm : Fintype.card D = 2*m) (hn : m+1 = Fintype.card V+4) : ∃ r w, Included r w ∧ ∃ φ : Iso (model r w) (core hd), admissible (B r) m (lengths φ) ∧ ∀ i, Catalog.num G m i = RowGraph.value r w (lengths φ) := by sorry
theorem realize {r : Row} {w : Witness} (h : Included r w) {l : E r → ℤ} (hl : admissible (B r) m l) : ∃ (D V : Type) (_f : Fintype D) (_v : Fintype V) (_d : DecidableEq D) (_u : DecidableEq V) (G : DartGraph D V) (hd : MinTwo G) (ψ : Iso (model r w) (core hd)), G.Connected ∧ Simple G ∧ Fintype.card D = 2*m ∧ m+1 = Fintype.card V + 4 ∧ lengths ψ = l ∧ (∀ i, Catalog.num G m i = RowGraph.value r w l) := by sorry
end Kemeny.Roster
end RowTransferSource
