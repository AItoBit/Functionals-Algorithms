import Queues
import Sorting
import Selection
import DynamicProgramming
import BraunCosts
import BraunPriorityQueue

/-!
# Executable examples

These finite checks supplement the general proofs. Run them with
`lake env lean Examples.lean` after building the chapter modules.
-/

namespace FunctionalAlgorithms
namespace Examples
open BraunPriorityQueue (get_min del_min)
open BraunTrees
open BraunTrees.Flex

def drain : ℕ → BinaryTrees.Tree ℕ → List ℕ
 | 0, _ => []
 | n+1, t => get_min t :: drain n (del_min t)

def checkArrayAndSorts (n : ℕ) : Bool :=
  let xs := (List.range n).map fun i => (i^2 + 5*i + n) % 17
  let ar := array xs
  let t := brauns1 xs
  let h := xs.foldl (fun hp x => BraunPriorityQueue.insert x hp) BraunPriorityQueue.empty
  let ys := xs.mergeSort
  [ list_fast t == xs, list_fast ar.1 == xs, size_fast t == n,
    list_fast (popHi ar).1 == xs.dropLast, list_fast (popLo ar).1 == xs.tail,
    list_fast (pushLo 19 ar).1 == 19 :: xs, list_fast (pushHi 19 ar).1 == xs ++ [19],
    list_fast (braun_of 19 n) == (List.replicate n 19),
    ys == Sorting.msort xs, ys == Sorting.msort_bu xs, ys == Sorting.msort2 xs,
    ys == Sorting.nmsort xs, ys == drain n h ].all id

#guard (List.range 128).all checkArrayAndSorts
#guard checkArrayAndSorts 1024


/-- All valid ranks on a list large enough to enter the recursive branch. -/
def checkRanks (xs : List ℕ) : Bool :=
  (List.range xs.length).all fun k =>
    Selection.mom_select k xs == (xs.mergeSort[k]?).getD 0

#guard checkRanks ((List.range 97).map (fun i => (i * 13 + 19) % 23))
#guard checkRanks (List.replicate 25 7)
#guard checkRanks (List.range 37).reverse

end Examples

namespace DynamicProgramming.BellmanFord
namespace Examples
def fig18 : Graph 4 := fun i j =>
  match i.val, j.val with
  | 0,1 => ((-1 : ℤ) : Weight)
  | 0,2 => 2
  | 1,2 => 5
  | 1,3 => 4
  | 2,1 => ((-1 : ℤ) : Weight)
  | 2,3 => 2
  | 2,4 => 3
  | 3,2 => ((-2 : ℤ) : Weight)
  | 3,4 => 2
  | _,_ => ⊤

def reaching : Graph 4 := fun i j => if i = 3 ∧ j = 2 then ((-3:ℤ):Weight) else fig18 i j
def isolated : Graph 4 := fun i j => if j = 4 then ⊤ else reaching i j


/-- Table 18.1, from zero to four allowed edges. -/
def distances : List (List Weight) :=
  [[⊤,⊤,⊤,⊤,0], [⊤,⊤,3,2,0], [5,6,3,1,0], [5,5,3,1,0], [4,5,3,1,0]]

#guard (List.range 5).map (row fig18 4) == distances
#guard (bellman_fordM fig18 4 empty).1 == some [4,5,3,1,0]
#guard (bellman_fordM reaching 4 empty).1 == none
#guard (bellman_fordM isolated 4 empty).1 == some [⊤,⊤,⊤,⊤,0]

end Examples
end DynamicProgramming.BellmanFord

namespace DynamicProgramming.OptimalBST.Examples

def weights : ℤ → ℕ
  | 1 => 10
  | 2 => 30
  | 3 => 15
  | 4 => 25
  | 5 => 20
  | _ => 0

#guard min_wpl (W weights) 1 5 == 200
#guard cost weights (opt_bst2 weights 1 5) == 200

end DynamicProgramming.OptimalBST.Examples
end FunctionalAlgorithms

namespace FunctionalAlgorithms.Queues.Examples

/-- Compare both queue representations with the list model. -/
def agreement (p : Pair.Q ℕ) (q : RealTime.Q ℕ) (xs : List ℕ) :=
  Pair.list p == xs && RealTime.list q == xs &&
  Pair.isEmpty p == xs.isEmpty && RealTime.isEmpty q == xs.isEmpty &&
  Pair.first p == xs.head? && RealTime.first q == xs.head?

def exhaustive (p : Pair.Q ℕ) (q : RealTime.Q ℕ) (xs : List ℕ) : ℕ → Bool
  | 0 => agreement p q xs
  | n+1 => agreement p q xs &&
    exhaustive (Pair.enq n p) (RealTime.enq n q) (xs ++ [n]) n &&
    exhaustive (Pair.deq p) (RealTime.deq q) xs.tail n

#guard exhaustive Pair.empty RealTime.empty [] 14

end FunctionalAlgorithms.Queues.Examples
