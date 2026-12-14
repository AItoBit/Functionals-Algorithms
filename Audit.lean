import Lean
import Basics
import Sorting
import Selection
import SelectionExercises
import SelectionTime
import BinaryTrees
import BinarySearchTrees
import AbstractDataTypes
import SetClients
import TwoThreeSet
import TwoThreeTrees
import RedBlackSet
import RedBlackTrees
import AVL
import AVLSet
import SetOperations
import BraunCosts
import BraunTrees
import Tries
import Huffman
import HuffmanSwaps
import LeftistHeaps
import BraunPriorityQueue
import BinomialHeaps
import DynamicProgramming
import Knuth
import AmortizedAnalysis
import Queues
import SplayTrees
import SkewHeaps
import PairingHeaps

/-!
Check the dependency closure of all theorems in the chapter modules, including
private and generated lemmas. We use the traversal behind `#print axioms` and
share the visited set across declarations to avoid revisiting Mathlib.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    Name.mkSimple "Basics",
    Name.mkSimple "Sorting",
    Name.mkSimple "Selection",
    Name.mkSimple "SelectionExercises",
    Name.mkSimple "SelectionTime",
    Name.mkSimple "BinaryTrees",
    Name.mkSimple "BinarySearchTrees",
    Name.mkSimple "AbstractDataTypes",
    Name.mkSimple "SetClients",
    Name.mkSimple "TwoThreeSet",
    Name.mkSimple "TwoThreeTrees",
    Name.mkSimple "RedBlackSet",
    Name.mkSimple "RedBlackTrees",
    Name.mkSimple "AVL",
    Name.mkSimple "AVLSet",
    Name.mkSimple "SetOperations",
    Name.mkSimple "BraunCosts",
    Name.mkSimple "BraunTrees",
    Name.mkSimple "Tries",
    Name.mkSimple "Huffman",
    Name.mkSimple "HuffmanSwaps",
    Name.mkSimple "LeftistHeaps",
    Name.mkSimple "BraunPriorityQueue",
    Name.mkSimple "BinomialHeaps",
    Name.mkSimple "DynamicProgramming",
    Name.mkSimple "Knuth",
    Name.mkSimple "AmortizedAnalysis",
    Name.mkSimple "Queues",
    Name.mkSimple "SplayTrees",
    Name.mkSimple "SkewHeaps",
    Name.mkSimple "PairingHeaps"]
  let mut total := 0
  let mut state : Lean.CollectAxioms.State := {}
  for mod in targets do
    let some idx := env.getModuleIdx? mod | throwError "Module {mod} is missing"
    let mut count := 0
    for name in env.header.moduleData[idx.toNat]!.constNames do
      let some info := env.find? name | continue
      if info.isAxiom then throwError "Unexpected foundational declaration {name}"
      if let .thmInfo _ := info then
        count := count + 1
        let (_, next) := ((Lean.CollectAxioms.collect name).run env).run state
        state := next
        for dep in state.axioms do
          unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
            throwError "Unexpected dependency {dep} in {name}"
    if count == 0 then throwError "No theorems found in {mod}"
    total := total + count
    logInfo m!"{mod}: checked {count} theorem declarations"
  logInfo m!"Checked {total} declarations including generated lemmas. Foundations: {state.axioms}"
