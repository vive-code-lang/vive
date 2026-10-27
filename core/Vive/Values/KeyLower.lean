import Vive.Values.Check
import Vive.Values.KeyProcedures

/-! Resolve finite generic instances and derive key operations before either
    execution or native rendering. Every resulting procedure is checked again
    with the ordinary value instruction and ownership rules. -/
namespace Vive.Values

private structure Instance where
  name : String
  types : List Ty
  deriving BEq, Inhabited

private def procedure (p : Checked) (name : String) : Result CheckedProc :=
  (p.procs.find? (·.decl.name == name)).elim (.error s!"unknown procedure '{name}'") .ok

private partial def instances (p : Checked) (at_ : Instance) (seen : List Instance) : Result (List Instance) := do
  if seen.contains at_ then return seen
  let proc ← procedure p at_.name
  let bindings := proc.decl.params.zip at_.types
  (← proc.reachable).foldlM (fun found (ins, _) => do
    if let .step (.call name types _ _) _ _ := ins then
      instances p ⟨name, types.map (·.subst bindings)⟩ found
    else pure found) (seen ++ [at_])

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

private def clone (p : Checked) (all : List Instance) (at_ : Instance)
    (instanceName : Instance → String) (keyName : Keys.Kind → Ty → String) : Result Proc := do
  let proc ← procedure p at_.name
  let d := proc.decl
  let bindings := d.params.zip at_.types
  let concrete := fun (s : Slot) => { s with ty := s.ty.subst bindings }
  if d.foreignSymbol.isSome then
    return { d with name := instanceName at_, args := d.args.map concrete }
  let slot := fun i => d.slots[i]!.name
  let mut locals := d.locals.map concrete
  let mut labels := []
  let mut body : Array Line := #[]
  let reachable ← proc.reachable
  for ((ins, pc), position) in reachable.zipIdx do
    let line := d.body[pc]!
    labels := labels ++ [(blockName pc, body.size)]
    let (words, extra) ← match ins with
      | .ret ok => pure ([if ok then ["return", "ok"] else ["return", "err"]], none)
      | .fault => pure ([["fault"]], none)
      | .jump target => pure ([["jump", blockName target]], none)
      | .step op yes no => do
        let targets := ["->", blockName yes, blockName no]
        match op with
        | .call name types args windows =>
          let target := Instance.mk name (types.map (·.subst bindings))
          unless all.contains target do throw s!"missing procedure instance '{name}'"
          let bound := fun (a : Arg) => match a with | .reg i => slot i | .lit v => toString v
          let actuals := args.zipIdx.map fun (i, position) =>
            match windows.find? (·.position == position) with
            | some w => s!"{slot i}[{bound w.start},{bound w.count}]"
            | none => slot i
          pure ([(["call", instanceName target] ++ actuals) ++ targets], none)
        | .hashRef dst key =>
          let .ref t := (d.slots[key]!.ty).subst bindings | throw "expected a borrowed key"
          pure ([["set", slot dst, "0"], ["call", keyName .hashRef t, slot key, slot dst] ++ targets], none)
        | .hash dst key =>
          let t := (d.slots[key]!.ty).subst bindings
          if dst == key then
            let mut temp := "key_snapshot"
            while (d.slots ++ locals).any (·.name == temp) do temp := temp ++ "_"
            pure ([["set", temp, slot key], ["set", slot dst, "0"], ["call", keyName .hash t, temp, slot dst] ++ targets],
              some ({ name := temp, ty := .word } : Slot))
          else pure ([["set", slot dst, "0"], ["call", keyName .hash t, slot key, slot dst] ++ targets], none)
        | .equal left right =>
          if left == right then pure ([["jump", blockName yes]], none)
          else
            let t := (d.slots[left]!.ty).subst bindings
            pure ([["call", keyName .equal t, slot left, slot right] ++ targets], none)
        | .compareKeys dst left right =>
          let t := (d.slots[left]!.ty).subst bindings
          if t == .word then
            pure ([["value.cmp", slot dst, slot left, slot right], ["jump", blockName yes]], none)
          else if left == right then pure ([["set", slot dst, "1"], ["jump", blockName yes]], none)
          else pure ([["set", slot dst, "1"],
            ["call", keyName .compare t, slot left, slot right, slot dst] ++ targets], none)
        | .relateRefs relation dst left right =>
          let .ref t := (d.slots[left]!.ty).subst bindings | throw "expected a borrowed key"
          if left == right then pure ([["set", slot dst, "1"], ["jump", blockName yes]], none)
          else pure ([["set", slot dst, "1"], ["call", keyName (.ofRef relation) t, slot left, slot right, slot dst] ++ targets], none)
        | _ =>
          let raw := line.words.takeWhile (fun w => w != "->" && w != "else")
          pure (if op.mayFail then ([raw ++ targets], none)
            else if (reachable[position + 1]?).map Prod.snd == some yes then ([raw], none)
            else ([raw, ["jump", blockName yes]], none))
    if let some fresh := extra then locals := locals ++ [fresh]
    for words in words do body := body.push { line with words, resolvedCall := none }
  return { d with
    name := instanceName at_
    byteMap := d.byteMap.map fun spec => { spec with mapper := instanceName ⟨spec.mapper, []⟩ }
    params := []
    keyParams := []
    orderParams := []
    args := d.args.map concrete
    locals := locals
    labels := labels
    body := body }

/-- Key operations are source derivation requests. Runtime code uses only
    ordinary checked calls, scalar operations, storage access and record moves. -/
def lowerKeys (p : Checked) (entry : String) : Result Checked := do
  let root ← procedure p entry
  unless root.decl.params.isEmpty do throw "execution requires a concrete entry procedure"
  let all ← instances p ⟨entry, []⟩ []
  let stem := freshPrefix entry
  let instanceName := fun (i : Instance) =>
    if i == ⟨entry, []⟩ then entry else stem ++ "proc_" ++ toString (all.idxOf i)
  let mut requests := []
  for at_ in all do
    let proc ← procedure p at_.name
    let bindings := proc.decl.params.zip at_.types
    for (ins, _) in ← proc.reachable do
      if let .step op _ _ := ins then
        match op with
        | .hashRef _ key =>
          let .ref t := proc.decl.slots[key]!.ty.subst bindings | throw "expected a borrowed key"
          requests ← request p requests .hashRef t
        | .hash _ key => requests ← request p requests .hash (proc.decl.slots[key]!.ty.subst bindings)
        | .equal key _ => requests ← request p requests .equal (proc.decl.slots[key]!.ty.subst bindings)
        | .compareKeys _ key _ => requests ← request p requests .compare (proc.decl.slots[key]!.ty.subst bindings)
        | .relateRefs relation _ key _ =>
          let .ref t := proc.decl.slots[key]!.ty.subst bindings | throw "expected a borrowed key"
          requests ← request p requests (.ofRef relation) t
        | _ => pure ()
  let types := (requests.map Prod.snd).eraseDups
  let keyName := fun kind t => stem ++ kindName kind ++ "_" ++ toString (types.idxOf t)
  let procs ← all.mapM (clone p all · instanceName keyName)
  let derived ← Keys.generate p.records requests keyName (fun n => stem ++ "lib_" ++ n)
  let checked ← check { records := p.records, procs := procs ++ derived }
  -- Borrowed key operations can run while an unrelated resource is unsettled.
  -- Each checked expansion must preserve that non-faulting effect.
  let readOps := requests.filterMap fun (kind,t) => match kind with
    | .compareRef | .equalRef | .hashRef => some (keyName kind t)
    | _ => none
  if !readOps.isEmpty then
    let faulty ← checked.faultingProcs
    for op in readOps do
      if faulty.contains op then throw "borrowed key operation can fault"
  let used ← instances checked ⟨entry, []⟩ []
  return { checked with procs := ← used.mapM (procedure checked ·.name) }

end Vive.Values
