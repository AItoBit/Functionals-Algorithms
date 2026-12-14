import Lean
import Basics
import Sorting
import Selection
import SelectionExercises
import SelectionTime
import BinaryTrees
import BinarySearchTrees
import AbstractDataTypes
import TwoThreeTrees
import RedBlackTrees
import AVL
import SetOperations
import LeftistHeaps
import SkewHeaps

/-!
Check the dependency closure of all theorems in the chapter modules, including
private and generated lemmas. We use the traversal behind `#print axioms` and
share the visited set across declarations to avoid revisiting Mathlib.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[Name.mkSimple "Basics", Name.mkSimple "Sorting", Name.mkSimple "Selection", Name.mkSimple "SelectionExercises", Name.mkSimple "SelectionTime", Name.mkSimple "BinaryTrees", Name.mkSimple "BinarySearchTrees", Name.mkSimple "AbstractDataTypes", Name.mkSimple "TwoThreeTrees", Name.mkSimple "RedBlackTrees", Name.mkSimple "AVL", Name.mkSimple "SetOperations", Name.mkSimple "LeftistHeaps", Name.mkSimple "SkewHeaps"]
  let mut total := 0
  let mut state : Lean.CollectAxioms.State := {}
  for mod in targets do
    let some idx := env.getModuleIdx? mod | throwError "Module {mod} is missing"
    let mut count := 0
    for name in env.header.moduleData[idx.toNat]!.constNames do
      let some info := env.find? name | continue
      if info.isAxiom then throwError "Unexpected axiom {name}"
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
