import Vive.Core.IR.Program
import Vive.Core.IR.RecordIndex
import Vive.Core.Methods.Diagnostic
import Vive.Core.Methods.Promises
import Vive.Core.Methods.Registry
import Vive.Core.Requirements.Predicate
import Vive.Core.Check.Type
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

inductive Registrar where
  | worker (name : String)
  | nominal (name : String)
  deriving BEq, Hashable

/-- A policy with a nominal receiver belongs to that type. Ordinary
    specializations and primitive policies belong to the operation. -/
def registrar (name : String) (policy : Bool) (first : Option Ty) : Registrar :=
  if policy then
    match first with
    | some (.named n _) => .nominal n
    | _ => .worker name
  else .worker name

def checkOwner (names : Thunk (RecordIndex records)) (b : MethodBinding) (m : Proc) : Result Unit := do
  let policy := m.isMethod || m.policyDefault
  match registrar m.name policy b.types.head? with
  | .nominal name =>
    let owner ← Check.requireRecord name (names.get.val name)
    unless owner.origin == b.origin do
      throw s!"only the defining module of '{name}' may bind this policy"
  | .worker _ =>
    if policy then
      unless b.types.head?.isSome do throw "a policy binding needs its receiver type"
      unless m.origin == b.origin do
        throw s!"only the defining module of '{b.method}' may bind a primitive receiver"
    else
      unless !m.params.isEmpty && m.nativeLeaf.isNone && m.byteMap.isNone && m.tabulate.isNone do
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
    throw <| if dest.isMethod then s!"'{methodName dest}' is a method. Bind an ordinary worker that calls it"
      else if family then "implementation parameters must match those of its target"
      else if b.openArity == 0 then "a binding must select an ordinary concrete procedure"
      else "a receiver binding needs one implementation parameter per open argument"
  if b.openArity != 0 && (dest.byteMap.isSome || dest.tabulate.isSome) then
    throw "a receiver binding must select an ordinary generic procedure"
  let bindings := assignments b m dest
  b.types.forM (Check.validType (fun n => names.get.val n) b.params false)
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

def familyBinding (b : MethodBinding) (dest : Proc) : Result Binding := do
  let .named n args :: associated := b.types | throw "expected a nominal receiver constructor"
  unless args == b.params.map Ty.var do
    throw "a generic receiver must apply its constructor to the impl parameters in order"
  let impl : InterfaceImpl := ⟨b.params,associated,dest.name⟩
  return .family n impl

def singleBinding (b : MethodBinding) (m dest : Proc) (receiver? : Option Ty)
    (registry : Registry) : Result Binding := do
  if let some policy := receiver? then
    if ((registry.row m).receivers.lookup policy).isSome then throw s!"duplicate receiver binding for '{b.method}<{policy.spelling},...>'"
    return .receiver policy dest.name
  if (registry.target? m b.types).isSome then
    throw s!"duplicate binding for '{b.method}<{String.intercalate "," (b.types.map Ty.spelling)}>'"
  return .tuple b.types dest.name

def checkAccess (b : MethodBinding) (m dest : Proc) : Result Unit :=
  if (m.isMethod || m.interfaceMember.isSome) && !m.requiredReadOnly.all dest.requiredReadOnly.contains then
    .error s!"'{b.target}' requires stronger access than '{b.method}'"
  else .ok ()

def selectBinding (b : MethodBinding) (m dest : Proc) (receiver? : Option Ty)
    (registry : Registry) : Result Binding := do
  checkAccess b m dest
  if m.interfaceMember.isSome then
    checkInterface b (registry.row m)
    if !b.params.isEmpty then return ← familyBinding b dest
  singleBinding b m dest receiver? registry

def bindImplementation (names : Thunk (RecordIndex records)) (scope : ProcedureScope) (registry : Registry)
    (b : MethodBinding) (m : Proc) : Result Binding := do
  let receiver? ← receiverType b m
  checkOwner names b m
  let dest ← scope.resolveBinding b.origin b.target b.targetIssuer?
  checkTarget names b m dest
  selectBinding b m dest receiver? registry

/-- Register a local method signature only when no import already supplies its row. -/
@[inline] def localSignatures (decls : List Proc) (imported : Rows) : MethodTable :=
  decls.filterMap fun d =>
    if d.isMethod && (imported.lookup d.name).isNone then some (d.name, {hasDefault := false}) else none

def link (p : Program) (scope : ProcedureScope) (imported : MethodTable := []) : Result MethodTable := do
  let records := RecordIndex.prepare p.records
  let known := Rows.of imported
  let mut registry := Registry.of (known.append (localSignatures scope.procs known))
  for b in p.bindings do
    let (m, entry) ← problemAt b.location do
      let m ← scope.resolveBinding b.origin b.method b.methodIssuer?
      return (m, ← bindImplementation records scope registry b m)
    registry := registry.install m entry
  let table := registry.rows.table
  unless table.isEmpty do checkGroups scope registry.rows
  return table

end Vive.Core.Methods
