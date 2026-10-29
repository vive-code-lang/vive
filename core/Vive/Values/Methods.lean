import Vive.Values.Check.Arguments

/-! Link compile-time procedure implementations in the module that owns their
    nominal policy type. Their bodies and all calls use ordinary Vive checking. -/
namespace Vive.Values.Methods

private structure Formal where
  ty : Ty
  entry : Bool
  yes : Bool
  no : Bool
  value : Bool
  roots : List Nat
  second : Option Nat
  deriving BEq

/-- Names belong to each declaration. Returned loans and both exit masks are
    compared in terms of the original formal positions. -/
private def formals (d : Proc) (bindings : List (String × Ty)) : List Formal :=
  let index := (d.args.map (·.name)).idxOf
  d.args.map fun s => ⟨s.ty.subst bindings, s.live, d.liveOnExit true s, d.liveOnExit false s,
    d.valueInputs.contains s.name, ((s.loanFrom.toList ++ s.otherOrigins).map index).mergeSort,
    s.secondView.map index⟩

def link (p : Program) (scope : ProcedureScope) : Result MethodTable := do
  let mut table : MethodTable := scope.procs.filterMap fun d => if d.isMethod then some (d.name, []) else none
  for b in p.bindings do
    let (method, target) ← problemAt b.location do
      let m ← scope.resolve b.origin b.method "method"
      unless m.isMethod do throw s!"'{b.method}' is not a method"
      unless b.types.length == m.params.length do throw s!"'{b.method}' expects {m.params.length} type arguments"
      let some (.named name _) := b.types.head? | throw "the first binding type must be a nominal policy"
      let owner ← Check.findRecord p name
      unless owner.origin == b.origin do throw s!"only the defining module of '{name}' may bind this policy"
      let dest ← scope.resolve b.origin b.target
      unless dest.params.isEmpty && !dest.isMethod && dest.foreignSymbol.isNone do
        throw "a method implementation must be an ordinary concrete procedure"
      let bindings := m.params.zip b.types
      for (param,ty) in bindings do
        Check.validTy p [] false ty
        if m.keyParams.contains param then Check.requireKey p dest ty
        if m.orderParams.contains param then Check.requireOrder p dest ty
      unless formals m bindings == formals dest [] do
        throw s!"'{b.target}' does not match the types, occupancy or returned loans of '{b.method}'"
      if ((table.lookup m.name).getD []).any (fun x => x.1 == b.types) then
        throw s!"duplicate binding for '{b.method}<{String.intercalate "," (b.types.map Ty.spelling)}>'"
      return (m.name, dest.name)
    table := table.map fun (name, targets) =>
      (name, if name == method then (b.types, target) :: targets else targets)
  return table

end Vive.Values.Methods
