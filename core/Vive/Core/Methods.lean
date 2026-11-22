import Vive.Core.Check.Operands
import Vive.Core.SourceScope

/-! Link concrete implementations owned by a nominal policy or by the author
    of an ordinary generic procedure. Their bodies and calls use ordinary checking. -/
namespace Vive.Core.Methods

private structure Formal where
  ty : Ty
  entry : Bool
  yes : Bool
  no : Bool
  value : Bool
  origins : Option (LoanOrigin Nat)
  brand : Option Vive.Core.IR.FieldIdentity
  deriving BEq

/-- Names belong to each declaration. Returned loans and both exit masks are
    compared in terms of the original formal positions. -/
private def formals (d : Proc) (bindings : List (String × Ty)) : List Formal :=
  let index := (d.args.map (·.name)).idxOf
  let canonical := fun (origins : LoanOrigin String) => match origins.map index with
    | o@(.alternatives ..) =>
      match o.roots.mergeSort with
      | first :: rest => LoanOrigin.choices first rest ()
      | [] => o
    | o => o
  d.args.map fun s => ⟨s.ty.subst bindings, s.live, d.liveOnExit true s, d.liveOnExit false s,
    d.valueInputs.contains s.name, s.origins.map canonical, s.brand⟩

/-- Alternate call targets agree on slot types, copies, loan origins, brands
    and the grant states visible on each ordinary outcome. -/
def sameFrame (a : Proc) (bindings : List (String × Ty)) (b : Proc) :=
  formals a bindings == formals b [] && a.capabilities.entry == b.capabilities.entry &&
  a.capabilities.yes == b.capabilities.yes && a.capabilities.no == b.capabilities.no

def link (p : Program) (scope : ProcedureScope) (imported : MethodTable := []) : Result MethodTable := do
  let mut table : MethodTable := imported ++ scope.procs.filterMap fun d =>
    if d.isMethod && (imported.lookup d.name).isNone then some (d.name, { hasDefault := false }) else none
  for b in p.bindings do
    let (name, implementations) ← problemAt b.location do
      let m ← scope.resolve b.origin b.method "procedure"
      unless b.types.length + b.openArity == m.params.length do throw s!"'{b.method}' expects {m.params.length} type arguments"
      let receiver? ← if b.openArity == 0 then pure none else do
        unless m.isMethod do throw "only a nominal method can bind open arguments"
        let [policy@(.named ..)] := b.types | throw "a receiver binding needs exactly one concrete nominal policy"
        pure (some policy)
      if m.isMethod || m.policyDefault then
        let some policy := b.types.head? | throw "a policy binding needs its receiver type"
        if let .named name _ := policy then
          let owner ← Check.findRecord p name
          unless owner.origin == b.origin do
            throw s!"only the defining module of '{name}' may bind this policy"
        else unless m.origin == b.origin do
          throw s!"only the defining module of '{m.name}' may bind a primitive receiver"
      else
        unless !m.params.isEmpty && !m.floatFamily && m.nativeLeaf.isNone && m.byteMap.isNone && m.tabulate.isNone do
          throw s!"'{b.method}' is not an ordinary generic procedure"
        unless m.origin == b.origin do throw s!"only the defining module of '{b.method}' may specialize it"
      let dest ← scope.resolve b.origin b.target
      unless m.isMethod || dest.origin == b.origin do
        throw s!"the specialization of '{b.method}' must be defined in its module"
      unless dest.params.length == b.openArity && !dest.isMethod && dest.nativeLeaf.isNone do
        if b.openArity == 0 then throw "a binding must select an ordinary concrete procedure"
        throw "a receiver binding needs one implementation parameter per open argument"
      if b.openArity != 0 && (dest.floatFamily || dest.byteMap.isSome || dest.tabulate.isSome) then
        throw "a receiver binding must select an ordinary generic procedure"
      let bindings := m.params.zip (b.types ++ dest.params.map Ty.var)
      b.types.forM (Check.validTy p [] false)
      Requirements.checkArguments p.records m bindings
      unless sameFrame m bindings dest do
        throw s!"'{b.target}' does not match the types, occupancy or returned loans of '{b.method}'"
      let current := (table.lookup m.name).getD { hasDefault := !m.isMethod }
      if m.interfaceMember then
        if b.openArity != 0 then throw "an interface implementation must fix its associated types"
        if current.targets.any (fun x => x.1.head? == b.types.head?) then
          throw s!"duplicate implementation of '{b.method}' for '{b.types.head!.spelling}'"
        unless m.requiredReadOnly.all dest.requiredReadOnly.contains do
          throw s!"'{b.target}' requires stronger access than '{b.method}'"
      if let some policy := receiver? then
        if (current.receivers.lookup policy).isSome then throw s!"duplicate receiver binding for '{b.method}<{policy.spelling},...>'"
        return (m.name, {current with receivers := (policy, dest.name) :: current.receivers})
      if current.targets.any (fun x => x.1 == b.types) then
        throw s!"duplicate binding for '{b.method}<{String.intercalate "," (b.types.map Ty.spelling)}>'"
      return (m.name, {current with targets := (b.types, dest.name) :: current.targets})
    table := (name, implementations) :: table.filter (fun row => row.1 != name)
  return table

end Vive.Core.Methods
