import Lean
import scripts.SorryProbe

/-!
Axiom audit for every module under `Solutions/`.

Lake globs already build `Solutions.+` without a root `Solutions.lean`.
Each lesson is self-contained, so the same name (for example `underflowMsg`)
occurs in more than one file. This executable walks `Solutions/` for `.lean`
files and imports one module per `importModules` environment. Merging them
would reject a later module for repeating a name from an earlier one.

A declaration may depend on

* `propext`
* `Classical.choice`
* `Quot.sound`

A module that actually runs the `bv_decide` tactic may also depend on

* `Lean.ofReduceBool`
* `Lean.trustCompiler`
* a generated `‹decl›._native.bv_decide.ax…` axiom (`Lean.Meta.nativeEqTrue` in
  Lean 4.37, which replaced the two compiler-trust axioms above)

`sorryAx` and any other custom axiom still fail the audit, including inside a
`bv_decide` module. `sorry` elaborates to `sorryAx`, so a stubbed solution fails.
`lake exe checkAxioms --expect-sorry` loads `scripts.SorryProbe` instead and
fails if that fixture is not reported.

The `#check` below is a build edge: Lake compiles the probe because this
module names it.
-/

set_option autoImplicit false

#check Scripts.SorryProbe.probe_uses_sorry

open Lean

namespace Scripts.CheckAxioms

def isKernelAxiom (name : Name) : Bool :=
  name == `propext || name == `Classical.choice || name == `Quot.sound

/-- Compiler trust used by `bv_decide`: the historical axioms, plus Lean 4.37's
generated `_native.bv_decide.ax…` constant. -/
def isBvDecideTrustAxiom (name : Name) : Bool :=
  name == `Lean.ofReduceBool || name == `Lean.trustCompiler ||
    (name.toString.splitOn "_native.bv_decide.ax").length > 1

def isAllowedAxiom (name : Name) (bvDecideModule : Bool) : Bool :=
  isKernelAxiom name || (bvDecideModule && isBvDecideTrustAxiom name)

def moduleNameOf? (env : Environment) (declName : Name) : Option Name :=
  match env.getModuleIdxFor? declName with
  | none => none
  | some idx => env.header.moduleNames[idx.toNat]?

structure Offender where
  mod : Name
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

/-- True when `code`, ignoring surrounding whitespace, is a `bv_decide` tactic line. -/
def invokesBvDecide (code : String) : Bool :=
  let trimmed := code.trimAscii.toString
  trimmed == "bv_decide" || trimmed.startsWith "bv_decide "

/-- The tactic itself, not a mention inside `--` or `/- -/` (comments may nest). -/
def usesBvDecideTactic (source : String) : Bool := Id.run do
  let chars := source.toList.toArray
  let mut index := 0
  let mut depth := 0
  let mut code := ""
  let mut found := false
  while index < chars.size do
    let current := chars[index]!
    let next := chars[index + 1]?
    if current == '\n' then
      if invokesBvDecide code then
        found := true
      code := ""
      index := index + 1
    else if depth == 0 && current == '-' && next == some '-' then
      index := index + 2
      while index < chars.size && chars[index]! != '\n' do
        index := index + 1
    else if current == '/' && next == some '-' then
      depth := depth + 1
      index := index + 2
    else if depth > 0 && current == '-' && next == some '/' then
      depth := depth - 1
      index := index + 2
    else
      if depth == 0 then
        code := code.push current
      index := index + 1
  return found || invokesBvDecide code

structure SolutionModule where
  name : Name
  usesBvDecide : Bool

def discoverSolutionModules : IO (Array SolutionModule) := do
  let root : System.FilePath := "Solutions"
  if !(← root.isDir) then
    throw <| IO.userError "axiom check: Solutions/ is not a directory (run from the package root)"
  let paths ← root.walkDir
  let mut found : Array SolutionModule := #[]
  for path in paths do
    if let some moduleName := moduleOfSolutionsFile path then
      let text ← IO.FS.readFile path
      found := found.push { name := moduleName, usesBvDecide := usesBvDecideTactic text }
  if found.isEmpty then
    throw <| IO.userError "axiom check: no .lean files under Solutions/"
  return found.qsort fun a b => a.name.toString < b.name.toString

def audit (env : Environment) (root : Name) (bvDecideModule : Bool) : IO (Array Offender × Nat) := do
  let mut offenders : Array Offender := #[]
  let mut checked : Nat := 0
  for (declName, _) in env.constants do
    let some moduleName := moduleNameOf? env declName | continue
    if moduleName.getRoot != root then
      continue
    checked := checked + 1
    let ctx : Core.Context := { fileName := "<axiom-check>", fileMap := default }
    let axioms ← Lean.Core.CoreM.toIO' (collectAxioms declName) ctx { env }
    let extra := axioms.filter fun name => !isAllowedAxiom name bvDecideModule
    if !extra.isEmpty then
      offenders := offenders.push { mod := moduleName, decl := declName, axioms := extra }
  return (offenders, checked)

unsafe def loadEnvironment (modules : Array Name) : IO Environment := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let imports := modules.map fun moduleName => ({ module := moduleName } : Import)
  importModules imports {} (leakEnv := true) (loadExts := true)

def reportOffenders (offenders : Array Offender) : IO Unit := do
  for offender in offenders do
    IO.eprintln s!"  {offender.mod}:{offender.decl}: {joinNames offender.axioms}"

end Scripts.CheckAxioms

open Scripts.CheckAxioms

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["--expect-sorry"] =>
    let env ← loadEnvironment #[`scripts.SorryProbe]
    let (offenders, checked) ← audit env `scripts false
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
    let mut offenders : Array Offender := #[]
    let mut checked : Nat := 0
    for module in modules do
      let tag := if module.usesBvDecide then " (bv_decide)" else ""
      IO.println s!"  {module.name}{tag}"
      let env ← loadEnvironment #[module.name]
      let (moduleOffenders, moduleChecked) ← audit env `Solutions module.usesBvDecide
      if moduleChecked == 0 then
        IO.eprintln s!"axiom check: {module.name} contributed no declarations"
        return 1
      offenders := offenders ++ moduleOffenders
      checked := checked + moduleChecked
    if offenders.isEmpty then
      let bvCount := (modules.filter (·.usesBvDecide)).size
      IO.println s!"axiom check: {modules.size} modules, {checked} declarations; only propext, Classical.choice, Quot.sound"
      IO.println s!"axiom check: {bvCount} bv_decide module(s) may also use Lean.ofReduceBool, Lean.trustCompiler, and _native.bv_decide axioms"
      return 0
    IO.eprintln s!"axiom check: {offenders.size} declaration(s) use disallowed axioms"
    reportOffenders offenders
    return 1
  | _ =>
    IO.eprintln "usage: checkAxioms [--expect-sorry]"
    return 2
