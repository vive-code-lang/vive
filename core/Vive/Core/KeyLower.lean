import Vive.Core.Check
import Vive.Core.KeyLower.Requests

/-! Resolve finite generic instances and derive key operations before either
    execution or native rendering. The ordinary checker validates generated
    procedure bodies with the same instruction and ownership rules as source. -/
namespace Vive.Core

open KeyLower (keyOperand? concreteInstances sourceGraph?)

def ProcInstance.spelling (i : ProcInstance) : String :=
  if i.types.isEmpty then i.name else
    i.name ++ "<" ++ String.intercalate "," (i.types.map Ty.spelling) ++ ">"

/-- Keep the workers reached after deriving key operations. Restore the
    lexical visibility of their source declarations. -/
def KeyLower.ConcreteImage.prune (image : KeyLower.ConcreteImage) (checked : Checked)
    (entry : String) (otherRoots : List String) : Result Checked := do
  let extras := otherRoots.filterMap fun n => (image.symbols.lookup ⟨n,[]⟩).map fun s => (⟨s,[]⟩ : ProcInstance)
  let reader := checked.instanceReader
  let used ← reader.instancesFrom (⟨entry,[]⟩ :: extras)
  let procs ← used.mapM (reader.procedure ·.name)
  let procs := if image.privateNames.isEmpty then procs else procs.map fun proc =>
    if image.privateNames.contains proc.decl.name then {proc with decl := {proc.decl with isPrivate := true}} else proc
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
      let target ← image.symbols.lookup callback
      return (symbol, {edit with target})}
  -- Borrowed key operations can run while an unrelated resource is unsettled.
  -- Each checked expansion must preserve that non-faulting effect.
  let readOps := requests.filterMap fun (kind,t) =>
    if kind.isBorrowedOp then some (keyName kind t) else none
  if !readOps.isEmpty then
    let faulty ← checked.faultingProcs
    for op in readOps do
      if faulty.contains op then throw "borrowed key operation can fault"
  return (← image.prune checked entry otherRoots, named)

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
  let reader := p.instanceReader
  for name in roots do
    let d ← reader.procedure name
    unless d.decl.params.isEmpty do throw s!"'{name}' requires concrete type arguments"
  let all ← reader.instancesFrom (roots.map fun n => ⟨n,[]⟩)
  if let some graph ← KeyLower.sourceGraphWith p reader.procedure (KeyLower.reusableBody p) all then return (graph,[])
  KeyLower.lowerInstances p entry all false rest

/-- A source graph keeps its own names. Specialization assigns private symbols
    and keeps the source instances available to diagnostic clients. -/
def Checked.reachable (p : Checked) (entry : String) : Result Checked :=
  (p.reachableNamed entry).map Prod.fst

end Vive.Core
