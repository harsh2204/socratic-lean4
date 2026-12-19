import Lean
import scripts.SorryProbe

/-!
Axiom audit for every module under `Solutions/`.

Lake globs already build `Solutions.+` without a root `Solutions.lean`.
This executable does not keep its own list of weeks: it walks `Solutions/`
for `.lean` files, imports those modules, and fails if any declaration
there depends on an axiom outside

* `propext`
* `Classical.choice`
* `Quot.sound`

`sorry` elaborates to `sorryAx`, so a stubbed solution fails the audit.
`lake exe checkAxioms --expect-sorry` loads `scripts.SorryProbe` instead
and fails if that fixture is not reported.

The `#check` below is a build edge: Lake compiles the probe because this
module names it.
-/

set_option autoImplicit false

#check Scripts.SorryProbe.probe_uses_sorry

open Lean

namespace Scripts.CheckAxioms

def isAllowedAxiom (name : Name) : Bool :=
  name == `propext || name == `Classical.choice || name == `Quot.sound

def moduleNameOf? (env : Environment) (declName : Name) : Option Name :=
  match env.getModuleIdxFor? declName with
  | none => none
  | some idx => env.header.moduleNames[idx.toNat]?

structure Offender where
  decl : Name
  axioms : Array Name

def joinNames (names : Array Name) : String :=
  ", ".intercalate (names.toList.map toString)

/-- `Solutions/Week01/Foo.lean` becomes `Solutions.Week01.Foo`, even if the path is absolute. -/
def moduleOfSolutionsFile (path : System.FilePath) : Option Name := do
  let stem ← path.fileStem
  if path.extension != some "lean" then
    none
  else
    let parentComponents := path.parent.map System.FilePath.components |>.getD []
    let afterRoot := parentComponents.dropWhile (· != "Solutions") |>.drop 1
    some <| (afterRoot ++ [stem]).foldl Name.mkStr `Solutions

def discoverSolutionModules : IO (Array Name) := do
  let root : System.FilePath := "Solutions"
  if !(← root.isDir) then
    throw <| IO.userError "axiom check: Solutions/ is not a directory (run from the package root)"
  let paths ← root.walkDir
  let mut names : Array Name := #[]
  for path in paths do
    if let some moduleName := moduleOfSolutionsFile path then
      names := names.push moduleName
  if names.isEmpty then
    throw <| IO.userError "axiom check: no .lean files under Solutions/"
  return names.qsort fun a b => a.toString < b.toString

def audit (env : Environment) (root : Name) : IO (Array Offender × Nat) := do
  let mut offenders : Array Offender := #[]
  let mut checked : Nat := 0
  for (declName, _) in env.constants do
    let some moduleName := moduleNameOf? env declName | continue
    if moduleName.getRoot != root then
      continue
    checked := checked + 1
    let ctx : Core.Context := { fileName := "<axiom-check>", fileMap := default }
    let axioms ← Lean.Core.CoreM.toIO' (collectAxioms declName) ctx { env }
    let extra := Array.filter (!isAllowedAxiom ·) axioms
    if !extra.isEmpty then
      offenders := offenders.push { decl := declName, axioms := extra }
  return (offenders, checked)

unsafe def loadEnvironment (modules : Array Name) : IO Environment := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let imports := modules.map fun moduleName => ({ module := moduleName } : Import)
  importModules imports {} (leakEnv := true) (loadExts := true)

def reportOffenders (offenders : Array Offender) : IO Unit := do
  for offender in offenders do
    IO.eprintln s!"  {offender.decl}: {joinNames offender.axioms}"

end Scripts.CheckAxioms

open Scripts.CheckAxioms

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["--expect-sorry"] =>
    let env ← loadEnvironment #[`scripts.SorryProbe]
    let (offenders, checked) ← audit env `scripts
    if checked == 0 then
      IO.eprintln "self-test: SorryProbe contributed no declarations"
      return 1
    let caughtSorry := offenders.any fun offender => offender.axioms.contains `sorryAx
    if !caughtSorry then
      IO.eprintln "self-test: expected sorryAx in scripts.SorryProbe, but the audit missed it"
      reportOffenders offenders
      return 1
    IO.println s!"self-test: detected sorryAx ({checked} scripts declarations scanned)"
    return 0
  | [] =>
    let modules ← discoverSolutionModules
    IO.println s!"axiom check: discovered {modules.size} Solutions module(s)"
    for moduleName in modules do
      IO.println s!"  {moduleName}"
    let env ← loadEnvironment modules
    let (offenders, checked) ← audit env `Solutions
    if checked == 0 then
      IO.eprintln "axiom check: discovered modules but found no Solutions declarations"
      return 1
    if offenders.isEmpty then
      IO.println s!"axiom check: {checked} declarations; only propext, Classical.choice, Quot.sound"
      return 0
    IO.eprintln s!"axiom check: {offenders.size} declaration(s) use disallowed axioms"
    reportOffenders offenders
    return 1
  | _ =>
    IO.eprintln "usage: checkAxioms [--expect-sorry]"
    return 2
