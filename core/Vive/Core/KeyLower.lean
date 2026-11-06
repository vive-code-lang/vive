import Vive.Core.Check
import Vive.Core.KeyLower.SourceGraph

/-! Resolve finite generic instances and derive key operations before either
    execution or native rendering. The ordinary checker validates generated
    procedure bodies with the same instruction and ownership rules as source. -/
namespace Vive.Core

open KeyLower (keyOperand? concreteInstances sourceGraph?)

private partial def request (p : Checked) (seen : List (Keys.Kind × Ty)) (kind : Keys.Kind) (t : Ty) :
    Result (List (Keys.Kind × Ty)) := do
  if seen.contains (kind,t) then return seen
  let found ← match kind.borrowed? with
    | some read => request p seen read t
    | none => if kind == .hashRef then request p seen .foldRef t else match t with
      | .word | .octet | .owner => pure seen
      | .named name args => do
        let some record := p.records.find? (·.name == name) | throw s!"unknown record '{name}'"
        let fields := if kind == .compareRef then record.orderFieldsAt args else record.fieldsAt args
        fields.foldlM (fun found f => request p found kind f.ty) seen
      | _ => throw s!"unresolved key type '{t.spelling}'"
  return found ++ [(kind,t)]

private def Keys.Kind.isBorrowedOp : Keys.Kind → Bool
  | .hashRef | .equalRef | .compareRef => true
  | _ => false

private def lowerInstances (p : Checked) (entry : String) (all : List ProcInstance)
    (keepConcrete : Bool) (otherRoots : List String := []) : Result (Checked × List (ProcInstance × String)) := do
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
        requests ← request p requests kind t
  if keepConcrete && p.methods.isEmpty && requests.isEmpty && all.all (·.types.isEmpty) then return (p, [])
  let image ← KeyLower.ConcreteImage.build p entry all requests
  let named := image.named
  let privateNames := image.privateNames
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
  let extras := otherRoots.filterMap fun n => (named.lookup ⟨n,[]⟩).map fun s => (⟨s,[]⟩ : ProcInstance)
  let used ← checked.instancesFrom (⟨entry,[]⟩ :: extras)
  let procs ← used.mapM (checked.procedure ·.name)
  let procs := if privateNames.isEmpty then procs else procs.map fun proc =>
    if privateNames.contains proc.decl.name then {proc with decl := {proc.decl with isPrivate := true}} else proc
  let values := p.procs.filter fun proc => !proc.decl.valueInputs.isEmpty
  if values.isEmpty then return ({ checked with procs }, named)
  let sources := named.filterMap fun (inst, symbol) =>
    (values.find? (·.decl.name == inst.name)).map fun src => (symbol, src.decl)
  let procs := procs.map fun proc =>
    match sources.lookup proc.decl.name with
    | some source => { proc with decl := ValueInputs.publicScope proc.decl source }
    | none => proc
  return ({checked with procs}, named)

/-- Specialize the entry's reachable instances and derive ordinary checked
    key procedures. A reference caller can keep executable source bodies. -/
def lowerKeys (p : Checked) (entry : String) (keepConcrete := false) : Result Checked := do
  return (← lowerInstances p entry (← concreteInstances p entry) keepConcrete).1

/-- Check the source once. A closed graph of ordinary concrete procedures
    keeps its lexical identities, checked slots, PCs and unwind lists when
    every instruction survives specialization. Discovery orders its workers. -/
def Checked.reachableNamed (p : Checked) (entry : String) : Result (Checked × List (ProcInstance × String)) := do
  let all ← concreteInstances p entry
  if let some graph ← sourceGraph? p all then return (graph, [])
  lowerInstances p entry all false

/-- All native roots in a link share one concrete instantiation and method resolution. -/
def Checked.specializeRoots (p : Checked) (roots : List String) : Result (Checked × List (ProcInstance × String)) := do
  let entry :: rest := roots | return ({p with procs := []},[])
  for name in roots do
    let d ← p.procedure name
    unless d.decl.params.isEmpty do throw s!"'{name}' requires concrete type arguments"
  let all ← p.instancesFrom (roots.map fun n => ⟨n,[]⟩)
  if let some graph ← sourceGraph? p all then return (graph,[])
  lowerInstances p entry all false rest

/-- A source graph keeps its own names. Specialization assigns private symbols
    and keeps the source instances available to diagnostic clients. -/
def Checked.reachable (p : Checked) (entry : String) : Result Checked :=
  (p.reachableNamed entry).map Prod.fst

end Vive.Core
