import Vive.Core.IR.Declarations

/-! Source locations and procedure names shared by the parser and checker. -/
namespace Vive.Core

def problemAt (loc : String) (r : Result α) : Result α :=
  r.mapError (fun msg => if msg.startsWith (loc ++ ":") then msg else s!"{loc}: {msg}")

def Check.atSource (loc : String) (r : Result α) : Result α :=
  r.mapError fun msg => s!"{loc}: {msg}"

/-- Internal continuation for the source refusal-propagation operator. -/
def Check.refusalLabel := "return err"

/-- Format the failing operation only on an error. A resolved label and the
    actual call make ownership and grant diagnostics actionable at the source. -/
def Proc.atInstruction (p : Proc) (pc : Nat) (result : Result α) : Result α :=
  result.mapError fun msg =>
    let line := p.body[pc]!
    let label := (p.labels.find? (·.2 == pc)).map (·.1) |>.getD (toString pc)
    s!"{line.location}: {msg} ({p.name}/{label}: {String.intercalate " " line.words})"

/-- Source-order declarations with indexed module-local and public lookup. -/
structure ProcedureScope where
  procs : List Proc
  locals : Std.HashMap (String × String) Proc := {}
  publics : Std.HashMap String Proc := {}
  names : Std.HashSet String := {}

private def ProcedureScope.index (procs : List Proc) : Result (ProcedureScope × Std.HashSet String) := do
  let mut locals : Std.HashMap (String × String) Proc := {}
  let mut publics : Std.HashMap String Proc := {}
  let mut names : Std.HashSet String := {}
  let mut shared : Std.HashSet String := {}
  for p in procs do
    let key := (p.origin, p.name)
    if locals.contains key || (!p.isPrivate && publics.contains p.name) then
      throw s!"{p.location}: duplicate procedure '{p.name}'"
    locals := locals.insert key p
    if !p.isPrivate then publics := publics.insert p.name p
    if names.contains p.name then shared := shared.insert p.name
    else names := names.insert p.name
  return (⟨procs, locals, publics, names⟩, shared)

def ProcedureScope.checkNames (procs : List Proc) : Result Unit := do
  discard <| ProcedureScope.index procs

def ProcedureScope.bind (procs : List Proc) (stablePrivate := false) : Result ProcedureScope := do
  let (scope, shared) ← ProcedureScope.index procs
  if shared.isEmpty && !stablePrivate then return scope
  let mut locals := scope.locals
  let mut linked := #[]
  let mut ids : Std.HashSet String := {}
  for (p, i) in procs.zipIdx do
    let d := if stablePrivate && p.isPrivate then
        {p with name := s!"{p.name}@{p.origin}"}
      else if p.isPrivate && shared.contains p.name then
        { p with name := s!"{p.name}@{i}" } else p
    if d.name != p.name then locals := locals.insert (p.origin, p.name) d
    -- '@' is unspellable in source; a programmatic declaration could still collide with a generated ID.
    if ids.contains d.name then throw "duplicate procedure name"
    ids := ids.insert d.name
    linked := linked.push d
  return { scope with procs := linked.toList, locals }

/-- Imported bodies have already bound their private names in their defining module. -/
def ProcedureScope.addImports (scope : ProcedureScope) (procs : List Proc) : Result ProcedureScope := do
  if procs.isEmpty then return scope
  let mut out := scope
  let mut ids := Std.HashSet.ofList (scope.procs.map (·.name))
  for d in procs do
    if ids.contains d.name then throw s!"{d.location}: duplicate linked procedure '{d.name}'"
    ids := ids.insert d.name
    out := {out with
      names := out.names.insert d.name
      publics := if d.isPrivate then out.publics else out.publics.insert d.name d}
  return {out with procs := scope.procs ++ procs}

def ProcedureScope.resolve (scope : ProcedureScope) (origin name : String)
    (kind := "procedure") : Result Proc := do
  if let some d := scope.locals[(origin, name)]? then return d
  if let some d := scope.publics[name]? then return d
  if scope.names.contains name then throw s!"procedure '{name}' is private to its module"
  throw s!"unknown {kind} '{name}'"

end Vive.Core
