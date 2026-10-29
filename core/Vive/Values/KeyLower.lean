import Vive.Values.Check
import Vive.Values.KeyProcedures
import Vive.Values.KeyLower.SourceGraph

/-! Resolve finite generic instances and derive key operations before either
    execution or native rendering. The ordinary checker validates generated
    procedure bodies with the same instruction and ownership rules as source. -/
namespace Vive.Values

open KeyLower (procedure instances keyOperand? concreteInstances sourceGraph?)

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

private def blockName (pc : Nat) := "block_" ++ toString pc

private def Keys.Kind.isBorrowedOp : Keys.Kind → Bool
  | .hashRef | .equalRef | .compareRef => true
  | _ => false

private def clone (p : Checked) (named : List (ProcInstance × String)) (nameAt : Nat → String)
    (at_ : ProcInstance) (ownName : String) (keyName : Keys.Kind → Ty → String) : Result Proc := do
  let proc ← procedure p at_.name
  -- The checked instructions already initialize private copies. Clone the
  -- body's actual bindings so the ordinary recheck does not copy them twice.
  let d := ValueInputs.bodyScope proc.decl
  let bindings := d.params.zip at_.types
  let concrete := fun (s : Slot) => { s with ty := s.ty.subst bindings }
  if d.foreignSymbol.isSome then
    return { d with name := ownName, params := [], args := d.args.map concrete }
  -- The checker elaborates a map body from its declaration after linking the mapper.
  if let some spec := d.byteMap then
    let mapper := match named.lookup ⟨spec.mapper, []⟩ with
      | some name => name
      | none => nameAt named.length
    return { d with name := ownName, byteMap := some { spec with mapper } }
  let slot := fun i => (Check.slotAt d i).name
  let keyTy := fun i => (Check.slotAt d i).ty.subst bindings
  let mut locals := d.locals.map concrete
  let mut labels := []
  let mut body : Array Line := #[]
  let mut pending ← proc.reachable
  while true do
    let (ins, pc) :: rest := pending | break
    pending := rest
    let line := d.body[pc]!
    labels := (blockName pc, body.size) :: labels
    let (words, extra) ← match ins with
      | .ret ok => pure ([if ok then ["return", "ok"] else ["return", "err"]], none)
      | .fault => pure ([["fault"]], none)
      | .jump target => pure ([["jump", blockName target]], none)
      | .step op yes no => do
        let targets := ["->", blockName yes, blockName no]
        match op with
        | .call name types args windows =>
          let target ← p.selectMethod (ProcInstance.ofCall name types bindings)
          let some symbol := named.lookup target | throw s!"missing procedure instance '{name}'"
          let bound := fun (a : Arg) => match a with | .reg i => slot i | .lit v => toString v
          let actuals := args.zipIdx.map fun (i, position) =>
            match windows.find? (·.position == position) with
            | some w => s!"{slot i}[{bound w.start},{bound w.count}]"
            | none => slot i
          pure ([(["call", symbol] ++ actuals) ++ targets], none)
        | .hashRef dst key =>
          let .ref t := keyTy key | throw "expected a borrowed key"
          pure ([["set", slot dst, "0"], ["call", keyName .hashRef t, slot key, slot dst] ++ targets], none)
        | .hash dst key =>
          let t := keyTy key
          if dst == key then
            let mut temp := "key_snapshot"
            while (d.slots ++ locals).any (·.name == temp) do temp := temp ++ "_"
            pure ([["set", temp, slot key], ["set", slot dst, "0"], ["call", keyName .hash t, temp, slot dst] ++ targets],
              some ({ name := temp, ty := .word } : Slot))
          else pure ([["set", slot dst, "0"], ["call", keyName .hash t, slot key, slot dst] ++ targets], none)
        | .equal left right =>
          if left == right then pure ([["jump", blockName yes]], none)
          else
            let t := keyTy left
            pure ([["call", keyName .equal t, slot left, slot right] ++ targets], none)
        | .compareKeys dst left right =>
          let t := keyTy left
          if t == .word then
            pure ([["value.cmp", slot dst, slot left, slot right], ["jump", blockName yes]], none)
          else if left == right then pure ([["set", slot dst, "1"], ["jump", blockName yes]], none)
          else pure ([["set", slot dst, "1"],
            ["call", keyName .compare t, slot left, slot right, slot dst] ++ targets], none)
        | .relateRefs relation dst left right =>
          let .ref t := keyTy left | throw "expected a borrowed key"
          if left == right then pure ([["set", slot dst, "1"], ["jump", blockName yes]], none)
          else pure ([["set", slot dst, "1"], ["call", keyName (.ofRef relation) t, slot left, slot right, slot dst] ++ targets], none)
        | _ =>
          let raw := line.words.takeWhile (fun w => w != "->" && w != "else")
          pure (if op.mayFail then ([raw ++ targets], none)
            else if rest.head?.map Prod.snd == some yes then ([raw], none)
            else ([raw, ["jump", blockName yes]], none))
    if let some fresh := extra then locals := locals ++ [fresh]
    for words in words do body := body.push { line with words, resolvedCall := none }
  return { d with
    name := ownName
    params := []
    keyParams := []
    orderParams := []
    valueInputs := []
    args := d.args.map concrete
    locals := locals
    labels := labels.reverse
    body := body }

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
