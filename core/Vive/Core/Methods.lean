import Vive.Core.IR.Program
import Vive.Core.IR.RecordIndex
import Vive.Core.Methods.Diagnostic
import Vive.Core.Methods.Promises
import Vive.Core.Methods.Rows
import Vive.Core.Requirements.Predicate
import Vive.Core.Check.SlotType
import Vive.Core.SourceScope

/-! Link concrete implementations owned by a nominal policy or by the author
    of an ordinary generic procedure. Their bodies and calls use ordinary checking. -/
namespace Vive.Core.Methods

private def receiverName? (types : List Ty) : Option String :=
  match types.head? with | some (.named n _) => some n | _ => none

/-- Alpha-rename the implementation parameters before comparing domains. -/
private def tuples (row : ProcedureBindings) : Std.HashSet (List Ty) :=
  let patterns := row.families.map fun (n,f) =>
    let params := (List.range f.params.length).map (fun i => Ty.var (toString i))
    Ty.named n params :: f.types params
  Std.HashSet.ofList (row.targets.map Prod.fst ++ patterns)

/-- A physical bind and a packaged provider obey the same interface as an impl.
    After resolving aliases, every sibling must be defined on the same tuples. -/
private def checkGroups (scope : ProcedureScope) (table : Rows) : Result Unit := do
  let mut groups : Std.HashMap (String × String) (List String × Std.HashSet (List Ty)) := {}
  for m in scope.procs do
    let some id := m.interfaceMember | continue
    let key := (m.origin,id.protocol)
    let domain := tuples ((table.lookup m.name).getD {hasDefault := false})
    if let some (members,prior) := groups[key]? then
      unless members == id.siblings do throw s!"{m.location}: duplicate interface '{id.protocol}'"
      unless prior.size == domain.size && domain.toList.all prior.contains do
        throw s!"{m.location}: all methods of '{id.protocol}' must implement the same receivers and associated types"
    else groups := groups.insert key (id.siblings,domain)

/-- An open receiver binding fixes a single nominal policy. The
    remaining arguments flow to the implementation in call order. -/
def receiverType (b : MethodBinding) (m : Proc) : Result (Option Ty) := do
  unless b.types.length + b.openArity == m.params.length do throw s!"'{b.method}' expects {m.params.length} type arguments"
  if b.openArity == 0 then pure none else do
    unless m.isMethod do throw "only a nominal method can bind open arguments"
    let [policy@(.named ..)] := b.types | throw "a receiver binding needs exactly one concrete nominal policy"
    pure (some policy)

def checkOwner (names : Thunk (RecordIndex records)) (b : MethodBinding) (m : Proc) : Result Unit := do
  if m.isMethod || m.policyDefault then
    let some policy := b.types.head? | throw "a policy binding needs its receiver type"
    if let .named name _ := policy then
      let owner ← Check.indexedRecord names.get.val name
      unless owner.origin == b.origin do
        throw s!"only the defining module of '{name}' may bind this policy"
    else unless m.origin == b.origin do
      throw s!"only the defining module of '{m.name}' may bind a primitive receiver"
  else
    unless !m.params.isEmpty && !m.floatFamily && m.nativeLeaf.isNone && m.byteMap.isNone && m.tabulate.isNone do
      throw s!"'{b.method}' is not an ordinary generic procedure"
    unless m.origin == b.origin do throw s!"only the defining module of '{b.method}' may specialize it"

/-- Instantiate the method's formals in the implementation's scope. -/
def assignments (b : MethodBinding) (m dest : Proc) :=
  let vars := dest.params.map Ty.var
  let tuple := if !b.params.isEmpty then TypeBindings.substTuple b.types (b.params.zip vars) else b.types ++ vars
  m.params.zip tuple

def permittedLeaf (m dest : Proc) :=
  dest.nativeLeaf.isNone || (m.interfaceMember.isSome && dest.nativeLeaf matches some (.indirect _))

def checkTarget (names : Thunk (RecordIndex records)) (b : MethodBinding) (m dest : Proc) : Result Unit := do
  unless m.isMethod || dest.origin == b.origin do
    throw s!"the specialization of '{b.method}' must be defined in its module"
  let family := !b.params.isEmpty
  if family && (m.interfaceMember.isNone || b.openArity != 0) then
    throw "parameterized implementations require an interface method"
  unless dest.params.length == b.openArity + b.params.length && !dest.isMethod && permittedLeaf m dest do
    if family then throw "implementation parameters must match those of its target"
    if b.openArity == 0 then throw "a binding must select an ordinary concrete procedure"
    throw "a receiver binding needs one implementation parameter per open argument"
  if b.openArity != 0 && (dest.floatFamily || dest.byteMap.isSome || dest.tabulate.isSome) then
    throw "a receiver binding must select an ordinary generic procedure"
  let bindings := assignments b m dest
  b.types.forM (Check.validType (fun n => Check.indexedRecord names.get.val n) b.params false)
  Requirements.checkArguments records m bindings
  unless sameFrame m bindings dest do
    throw (frameMismatch m bindings dest)

def checkInterface (b : MethodBinding) (current : ProcedureBindings) : Result Unit := do
  let family := !b.params.isEmpty
  if b.openArity != 0 then throw "an interface implementation must fix its associated types"
  let constructor := receiverName? b.types
  let provided := constructor.bind current.families.lookup
  if provided.isSome || current.targets.any (fun x =>
      if family then receiverName? x.1 == constructor else x.1.head? == b.types.head?) then
    throw s!"duplicate implementation of '{b.method}' for '{b.types.head!.spelling}'"

/-- A source binding installs one concrete tuple, open receiver or
    generic family in the selected procedure's row. -/
inductive Binding where
  | tuple (types : List Ty) (target : String)
  | receiver (type : Ty) (target : String)
  | family (name : String) (target : InterfaceImpl)

@[inline] def Binding.insert (row : ProcedureBindings) : Binding → ProcedureBindings
  | .tuple ts t => {row with targets := (ts,t)::row.targets}
  | .receiver ty t => {row with receivers := (ty,t)::row.receivers}
  | .family key f => {row with families := (key,f)::row.families}

def familyBinding (b : MethodBinding) (dest : Proc) : Result Binding := do
  let .named n args :: associated := b.types | throw "expected a nominal receiver constructor"
  unless args == b.params.map Ty.var do
    throw "a generic receiver must apply its constructor to the impl parameters in order"
  let impl : InterfaceImpl := ⟨b.params,associated,dest.name⟩
  return .family n impl

def singleBinding (b : MethodBinding) (dest : Proc) (receiver? : Option Ty)
    (current : ProcedureBindings) : Result Binding := do
  if let some policy := receiver? then
    if (current.receivers.lookup policy).isSome then throw s!"duplicate receiver binding for '{b.method}<{policy.spelling},...>'"
    return .receiver policy dest.name
  if (current.targets.lookup b.types).isSome then
    throw s!"duplicate binding for '{b.method}<{String.intercalate "," (b.types.map Ty.spelling)}>'"
  return .tuple b.types dest.name

def checkAccess (b : MethodBinding) (m dest : Proc) : Result Unit :=
  if (m.isMethod || m.interfaceMember.isSome) && !m.requiredReadOnly.all dest.requiredReadOnly.contains then
    .error s!"'{b.target}' requires stronger access than '{b.method}'"
  else .ok ()

def selectBinding (b : MethodBinding) (m dest : Proc) (receiver? : Option Ty)
    (current : ProcedureBindings) : Result Binding := do
  checkAccess b m dest
  if m.interfaceMember.isSome then
    checkInterface b current
    if !b.params.isEmpty then return ← familyBinding b dest
  singleBinding b dest receiver? current

def bindImplementation (names : Thunk (RecordIndex records)) (scope : ProcedureScope) (table : Rows)
    (b : MethodBinding) (m : Proc) : Result ProcedureBindings := do
  let receiver? ← receiverType b m
  checkOwner names b m
  let dest ← scope.resolve b.origin b.target
  checkTarget names b m dest
  let current := (table.lookup m.name).getD { hasDefault := !m.isMethod }
  let entry ← selectBinding b m dest receiver? current
  return Binding.insert current entry

/-- Register a local method signature only when no import already supplies its row. -/
@[inline] def localSignatures (decls : List Proc) (imported : Rows) : MethodTable :=
  decls.filterMap fun d =>
    if d.isMethod && (imported.lookup d.name).isNone then some (d.name, {hasDefault := false}) else none

def link (p : Program) (scope : ProcedureScope) (imported : MethodTable := []) : Result MethodTable := do
  let records := RecordIndex.prepare p.records
  let known := Rows.of imported
  let mut rows := known.append (localSignatures scope.procs known)
  for b in p.bindings do
    let (name, implementations) ← problemAt b.location do
      let m ← scope.resolve b.origin b.method "procedure"
      return (m.name, ← bindImplementation records scope rows b m)
    rows := rows.insert name implementations
  let table := rows.table
  unless table.isEmpty do checkGroups scope rows
  return table

end Vive.Core.Methods
