import Vive.Values.Aliases
import Vive.Values.SourceScope

/-! Validate declaration parameters and instantiate private float families. -/
namespace Vive.Values.Check

def unique [BEq α] (what : String) (xs : List α) : Result Unit := do
  unless xs.eraseDups.length == xs.length do throw s!"duplicate {what}"

def checkParams (params : List String) : Result Unit := do
  unique "type parameter" params
  for name in params do
    if reservedTypeName name then throw s!"reserved type parameter '{name}'"

/-- Check every width even when no entry reaches the family. Calls keep their
    source spelling and the concrete type arguments chosen in their lexical scope. -/
def floatImplementations (scope : ProcedureScope) (d : Proc) : Result (List Proc) := do
  let parameter ← problemAt d.location do
    checkParams d.params
    unless d.isPrivate && d.keyParams.isEmpty && d.orderParams.isEmpty &&
        d.foreignSymbol.isNone && d.byteMap.isNone && d.tabulate.isNone do
      throw "a float parameter requires an ordinary private, single-parameter procedure"
    let [parameter] := d.params | throw "a float parameter must be the only type parameter"
    for precision in floatFamilyDomain do
      if scope.names.contains (d.floatInstanceName precision) then throw "duplicate procedure name"
    pure parameter
  let body ← d.body.mapM fun line => do
    if line.resolvedCall.isSome then return line
    let "call" :: target :: _ := line.words | return line
    problemAt line.location do
      let (_, args) ← nameArg target
      return { line with resolvedCall := some (← args.mapM (parseTy d.params)) }
  return floatFamilyDomain.map fun precision =>
    let bindings := [(parameter, Ty.fp precision)]
    let slot := fun (s : Slot) => { s with ty := s.ty.subst bindings }
    let line := fun (l : Line) => match l.resolvedCall with
      | none => l
      | some ts => { l with resolvedCall := some (ts.map (·.subst bindings)) }
    { d with
      name := d.floatInstanceName precision
      params := []
      floatFamily := false
      args := d.args.map slot
      locals := d.locals.map slot
      body := body.map line }

end Vive.Values.Check
