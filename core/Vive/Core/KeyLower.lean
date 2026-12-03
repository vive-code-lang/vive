import Vive.Core.Check
import Vive.Core.KeyLower.SourceGraph

/-! Resolve finite generic instances and derive key operations before either
    execution or native rendering. The ordinary checker validates generated
    procedure bodies with the same instruction and ownership rules as source. -/
namespace Vive.Core

open KeyLower (keyOperand? concreteInstances sourceGraph?)

def ProcInstance.spelling (i : ProcInstance) : String :=
  if i.types.isEmpty then i.name else
    i.name ++ "<" ++ String.intercalate "," (i.types.map Ty.spelling) ++ ">"

private partial def request (records : List Record) (seen : List (Keys.Kind × Ty)) (kind : Keys.Kind) (t : Ty) :
    Result (List (Keys.Kind × Ty)) := do
  if seen.contains (kind,t) then return seen
  let found ← match kind.borrowed? with
    | some read => request records seen read t
    | none => if kind == .hashRef then request records seen .foldRef t else match t with
      | .word | .octet | .integer _ | .owner => pure seen
      | .named name args => do
        let some record := records.find? (·.name == name) | throw s!"unknown record '{name}'"
        let fields := if kind == .compareRef then record.orderFieldsAt args else record.fieldsAt args
        fields.foldlM (fun found f => request records found kind f.ty) seen
      | _ => throw s!"unresolved key type '{t.spelling}'"
  return found ++ [(kind,t)]

private def Keys.Kind.isBorrowedOp : Keys.Kind → Bool
  | .hashRef | .equalRef | .compareRef => true
  | _ => false

/-- Dependency order used to number the concrete structural key workers. -/
def KeyLower.requests (p : Checked) (all : List ProcInstance) : Result (List (Keys.Kind × Ty)) := do
  let mut requests := []
  for at_ in all do
    let proc ← p.procedure at_.name
    -- Instance discovery already validated this body's reachable graph.
    if !proc.code.any (fun ins => (keyOperand? ins).isSome) then continue
    let bindings := proc.decl.params.zip at_.types
    for (ins, _) in ← proc.reachable do
      if let some (kind, slot) := keyOperand? ins then
        let ty := (Check.slotAt proc.decl slot).ty.subst bindings
        let t ← if kind.isBorrowedOp then do
          let .ref t := ty | throw "expected a borrowed key"
          pure t
        else pure ty
        requests ← request p.records requests kind t
  return requests

/-- Keep the workers reached after deriving key operations. Restore the
    lexical visibility and argument names of their source declarations. -/
def KeyLower.ConcreteImage.prune (image : KeyLower.ConcreteImage) (source checked : Checked)
    (entry : String) (otherRoots : List String) : Result Checked := do
  let extras := otherRoots.filterMap fun n => (image.named.lookup ⟨n,[]⟩).map fun s => (⟨s,[]⟩ : ProcInstance)
  let used ← checked.instancesFrom (⟨entry,[]⟩ :: extras)
  let procs ← used.mapM (checked.procedure ·.name)
  let procs := if image.privateNames.isEmpty then procs else procs.map fun proc =>
    if image.privateNames.contains proc.decl.name then {proc with decl := {proc.decl with isPrivate := true}} else proc
  let values := source.procs.filter fun proc => !proc.decl.valueInputs.isEmpty
  if values.isEmpty then return {checked with procs}
  let sources := image.named.filterMap fun (inst, symbol) =>
    (values.find? (·.decl.name == inst.name)).map fun src => (symbol, src.decl)
  let procs := procs.map fun proc =>
    match sources.lookup proc.decl.name with
    | some source => { proc with decl := ValueInputs.publicScope proc.decl source }
    | none => proc
  return {checked with procs}

def KeyLower.lowerInstances (p : Checked) (entry : String) (all : List ProcInstance)
    (keepConcrete : Bool) (otherRoots : List String := []) : Result (Checked × List (ProcInstance × String)) := do
  let requests ← KeyLower.requests p all
  if keepConcrete && p.methods.isEmpty && requests.isEmpty && all.all (·.types.isEmpty) then return (p, [])
  let image ← KeyLower.ConcreteImage.build p entry all requests
  let named := image.named
  let keyName := image.keyName
  let checked ← image.recheck
  let checked := if p.residentEdits.isEmpty then checked else
    {checked with residentEdits := named.filterMap fun (inst, symbol) => do
      let edit ← p.residentEdits.lookup inst.name
      -- The generated worker forwards its own type arguments to the callback.
      let callback ← (p.selectMethod {inst with name := edit.target}).toOption
      let target ← named.lookup callback
      return (symbol, {edit with target})}
  -- Borrowed key operations can run while an unrelated resource is unsettled.
  -- Each checked expansion must preserve that non-faulting effect.
  let readOps := requests.filterMap fun (kind,t) =>
    if kind.isBorrowedOp then some (keyName kind t) else none
  if !readOps.isEmpty then
    let faulty ← checked.faultingProcs
    for op in readOps do
      if faulty.contains op then throw "borrowed key operation can fault"
  return (← image.prune p checked entry otherRoots, named)

/-- Specialize the entry's reachable instances and derive ordinary checked
    key procedures. A reference caller can keep executable source bodies. -/
def lowerKeys (p : Checked) (entry : String) (keepConcrete := false) : Result Checked := do
  return (← KeyLower.lowerInstances p entry (← concreteInstances p entry) keepConcrete).1

/-- Check the source once. A closed graph of ordinary concrete procedures
    keeps its lexical identities, checked slots, PCs and unwind lists when
    every instruction survives specialization. Discovery orders its workers. -/
def Checked.reachableNamed (p : Checked) (entry : String) : Result (Checked × List (ProcInstance × String)) := do
  let all ← concreteInstances p entry
  if let some graph ← sourceGraph? p all then return (graph, [])
  KeyLower.lowerInstances p entry all false

structure RootReader where
  select : String → Result (Checked × List (ProcInstance × String))

/-- All roots of a batch share source-body decisions and the lexical index.
    A parameterized callee still resolves its own substitution and dispatch. -/
def Checked.rootReader (p : Checked) : RootReader :=
  let bodies := p.procs.foldr (fun q m => m.insert q.decl.name
      (q, Thunk.mk fun _ => KeyLower.reusableBody p q,
       Thunk.mk fun _ => do p.selectCallees (← q.calleesAt [])))
    ({} : Std.HashMap String (CheckedProc × Thunk Bool × Thunk (Result (List ProcInstance))))
  let find := fun (n : String) => bodies[n]?.elim (.error s!"unknown procedure '{n}'") .ok
  ⟨fun entry => do
    let root ← find entry
    unless root.1.decl.params.isEmpty do throw "execution requires a concrete entry procedure"
    let all ← ProcInstance.reachableFromRoots [⟨entry,[]⟩] fun inst => do
      let (q,_,callee) ← find inst.name
      if inst.types.isEmpty then callee.get else p.selectCallees (← q.calleesAt inst.types)
    if let some graph ← KeyLower.sourceGraphWith p (fun n => (find n).map Prod.fst)
        (fun q => bodies[q.decl.name]?.any (·.2.1.get)) all then return (graph,[])
    KeyLower.lowerInstances p entry all false⟩

def Checked.prepareRoots (p : Checked) : String → Result (Checked × List (ProcInstance × String)) := p.rootReader.select

/-- All native roots in a link share one concrete instantiation and method resolution. -/
def Checked.specializeRoots (p : Checked) (roots : List String) : Result (Checked × List (ProcInstance × String)) := do
  let entry :: rest := roots | return ({p with procs := []},[])
  for name in roots do
    let d ← p.procedure name
    unless d.decl.params.isEmpty do throw s!"'{name}' requires concrete type arguments"
  let all ← p.instancesFrom (roots.map fun n => ⟨n,[]⟩)
  if let some graph ← sourceGraph? p all then return (graph,[])
  KeyLower.lowerInstances p entry all false rest

/-- A source graph keeps its own names. Specialization assigns private symbols
    and keeps the source instances available to diagnostic clients. -/
def Checked.reachable (p : Checked) (entry : String) : Result Checked :=
  (p.reachableNamed entry).map Prod.fst

end Vive.Core
