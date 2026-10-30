import Vive.Values.Check
import Vive.Values.KeyProcedures
import Vive.Values.KeyLower.Clone
import Vive.Values.KeyLower.SourceGraph

/-! Resolve finite generic instances and derive key operations before either
    execution or native rendering. The ordinary checker validates generated
    procedure bodies with the same instruction and ownership rules as source. -/
namespace Vive.Values

open KeyLower (clone procedure instances keyOperand? concreteInstances sourceGraph?)

private partial def request (p : Checked) (seen : List (Keys.Kind × Ty)) (kind : Keys.Kind) (t : Ty) :
    Result (List (Keys.Kind × Ty)) := do
  if seen.contains (kind,t) then return seen
  let found ← match kind with
    | .hash => request p seen .fold t
    | .hashRef => request p seen .foldRef t
    | _ => match t with
      | .word | .owner => pure seen
      | .named name args => do
        let some record := p.records.find? (·.name == name) | throw s!"unknown record '{name}'"
        let fields := if kind == .compareRef then record.orderFieldsAt args else record.fieldsAt args
        fields.foldlM (fun found f => request p found kind f.ty) seen
      | _ => throw s!"unresolved key type '{t.spelling}'"
  return found ++ [(kind,t)]

private def freshPrefix (entry : String) : String := Id.run do
  let mut stem := "__vive_"
  while entry.startsWith stem do stem := stem ++ "_"
  return stem

private def kindName : Keys.Kind → String
  | .foldRef => "fold_ref" | .hashRef => "hash_ref"
  | .fold => "fold" | .hash => "hash" | .equal => "equal" | .compare => "compare" | .compareRef => "compare_ref" | .equalRef => "equal_ref"

private def Keys.Kind.isBorrowedOp : Keys.Kind → Bool
  | .hashRef | .equalRef | .compareRef => true
  | _ => false

private def lowerInstances (p : Checked) (entry : String) (all : List ProcInstance)
    (keepConcrete : Bool) : Result Checked := do
  let mut requests := []
  for at_ in all do
    let proc ← procedure p at_.name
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
  if keepConcrete && p.methods.isEmpty && requests.isEmpty && all.all (·.types.isEmpty) then return p
  let stem := freshPrefix entry
  let nameAt := fun (index : Nat) => stem ++ "proc_" ++ toString index
  let named := all.mapIdx fun index inst =>
    (inst, if inst == ⟨entry, []⟩ then entry else nameAt index)
  let types := (requests.map Prod.snd).eraseDups
  let keyName := fun kind t => stem ++ kindName kind ++ "_" ++ toString (types.idxOf t)
  let procs ← named.mapM fun (inst, symbol) => clone p named nameAt inst symbol keyName
  let derived ← Keys.generate p.records requests keyName (fun n => stem ++ "lib_" ++ n)
  -- Each cloned call already names its checked target. Its fresh concrete
  -- symbol must link even when its private implementation came from another
  -- module. Keep lexical origins for field access and private foreign grants.
  let privateNames : _root_.Std.HashSet String := procs.foldl (fun names d =>
    if d.isPrivate && d.foreignSymbol.isNone then names.insert d.name else names) {}
  let linked := procs.map fun d =>
    if d.isPrivate && d.foreignSymbol.isNone then {d with isPrivate := false} else d
  let checked ← check { records := p.records, procs := linked ++ derived }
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
  let used ← instances checked entry
  let procs ← used.mapM (procedure checked ·.name)
  let procs := if privateNames.isEmpty then procs else procs.map fun proc =>
    if privateNames.contains proc.decl.name then {proc with decl := {proc.decl with isPrivate := true}} else proc
  let values := p.procs.filter fun proc => !proc.decl.valueInputs.isEmpty
  if values.isEmpty then return { checked with procs }
  let sources := named.filterMap fun (inst, symbol) =>
    (values.find? (·.decl.name == inst.name)).map fun src => (symbol, src.decl)
  return { checked with procs := procs.map fun proc =>
    match sources.lookup proc.decl.name with
    | some source => { proc with decl := ValueInputs.publicScope proc.decl source }
    | none => proc }

/-- Specialize the entry's reachable instances and derive ordinary checked
    key procedures. A reference caller can keep executable source bodies. -/
def lowerKeys (p : Checked) (entry : String) (keepConcrete := false) : Result Checked := do
  lowerInstances p entry (← concreteInstances p entry) keepConcrete

/-- Check the source once. A closed graph of ordinary concrete procedures
    keeps its lexical identities, checked slots, PCs and unwind lists when
    every instruction survives specialization. Discovery orders its workers. -/
def withSourceLowering (source : Program) (finish : Checked → (String → Result Checked) → α)
    (multipleEntries := false) : Result α := do
  let checked ← check source
  let lowerWith := fun (discover : String → Result (List ProcInstance))
      (admitGraph : List ProcInstance → Result (Option Checked)) => finish checked fun entry => do
    let all ← discover entry
    if let some graph ← admitGraph all then return graph
    lowerInstances checked entry all false
  return if multipleEntries then KeyLower.withSourceGraphs checked lowerWith
    else lowerWith (concreteInstances checked) (sourceGraph? checked)

def prepareSourceLowering (source : Program) : Result (String → Result Checked) :=
  withSourceLowering source fun _ lower => lower

end Vive.Values
