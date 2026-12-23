/-
Copyright (c) 2026 Mou Lin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: Mou Lin
-/
import Lean

/-!
# A local version of Comparator's check

Usage, from `lean/` after `lake build`:

    lake env lean --run scripts/CheckChallenge.lean ComparatorChallenges/EtaleFibrations.json

This program reads a Comparator configuration, imports the challenge module and the solution
module into two separate environments, and performs the comparison of Comparator's `compareAt`:

* every theorem in `theorem_names` exists in both environments as a theorem with the same name,
  universe parameters and statement;
* every constant used by these statements, and recursively every constant used by those
  constants, is identical (`ConstantInfo` equality, including values) in both environments;
* the proofs in the solution use only the axioms in `permitted_axioms`.

Unlike [Comparator](https://github.com/leanprover/comparator), it does not export the
environments with `lean4export`, does not run the solution build in a sandbox, and does not
re-check proofs with a kernel beyond what `lake build` already did. It does not support
`definition_names` (the configuration of this project has none). Use Comparator on Linux for the
sandboxed check.
-/

open Lean

structure Config where
  challenge_module : String
  solution_module : String
  theorem_names : Array String
  definition_names : Option (Array String) := none
  permitted_axioms : Array String
  enable_nanoda : Option Bool := none
  deriving FromJson

deriving instance BEq for Lean.QuotKind
deriving instance BEq for Lean.QuotVal
deriving instance BEq for Lean.InductiveVal
deriving instance BEq for Lean.ConstantInfo

/-- The constants occurring in a declaration (statement, value, constructors, recursor rules). -/
def usedConsts : ConstantInfo → Array Name
  | .axiomInfo v => v.type.getUsedConstants
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .quotInfo v => v.type.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray ++ v.all.toArray
  | .ctorInfo v => v.type.getUsedConstants.push v.induct
  | .recInfo v => v.type.getUsedConstants ++ v.all.toArray ++
      v.rules.toArray.flatMap (·.rhs.getUsedConstants)

def load (m : Name) : IO Environment :=
  importModules #[{ module := m }] {} (trustLevel := 1024)

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: CheckChallenge <config.json>"; return 2
  let cfg ← IO.ofExcept <| (Json.parse (← IO.FS.readFile path)) >>= fromJson? (α := Config)
  if !(cfg.definition_names.getD #[]).isEmpty then
    IO.eprintln "definition_names is not supported by this checker"; return 2
  initSearchPath (← findSysroot)
  let challenge ← load cfg.challenge_module.toName
  let solution ← load cfg.solution_module.toName
  let targets := cfg.theorem_names.map String.toName
  let mut worklist : Array Name := #[]
  for t in targets do
    let some (.thmInfo c) := challenge.find? t
      | IO.eprintln s!"FAIL: {t} is not a theorem of the challenge"; return 1
    let some (.thmInfo s) := solution.find? t
      | IO.eprintln s!"FAIL: {t} is not a theorem of the solution"; return 1
    unless c.levelParams == s.levelParams && c.type == s.type do
      IO.eprintln s!"FAIL: the statements of {t} differ"; return 1
    worklist := worklist ++ c.type.getUsedConstants
  let mut checked : NameHashSet := {}
  let mut ours := 0
  while !worklist.isEmpty do
    let n := worklist.back!
    worklist := worklist.pop
    if checked.contains n then continue
    checked := checked.insert n
    let some c := challenge.find? n
      | IO.eprintln s!"FAIL: {n} not found in the challenge"; return 1
    let some s := solution.find? n
      | IO.eprintln s!"FAIL: {n} not found in the solution"; return 1
    unless c == s do
      IO.eprintln s!"FAIL: {n} differs between challenge and solution"; return 1
    if (`EtaleFibrations).isPrefixOf n then ours := ours + 1
    worklist := worklist ++ (usedConsts s).filter (!checked.contains ·)
  IO.println s!"statements match: {targets.size} theorems; {checked.size} constants used by the \
    statements are identical, {ours} of them from this project"
  let permitted := cfg.permitted_axioms.map String.toName
  for t in targets do
    let (_, st) := ((CollectAxioms.collect t).run solution).run {}
    let bad := st.axioms.filter (!permitted.contains ·)
    unless bad.isEmpty do
      IO.eprintln s!"FAIL: {t} uses the axioms {bad}"; return 1
    IO.println s!"{t}: axioms {st.axioms.qsort Name.lt}"
  IO.println "OK: the solution proves the challenge statements with the permitted axioms"
  return 0
