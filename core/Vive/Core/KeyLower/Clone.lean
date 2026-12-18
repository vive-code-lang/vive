import Vive.Source.Call
import Vive.Source.Delimited
import Vive.Source.LayoutQuery
import Vive.Identifier.Fresh
import Vive.Core.Check.Continuation
import Vive.Core.Check.Ordinals
import Vive.Core.Instantiation.Names
import Vive.Core.KeyLower.SourceGraph
import Vive.Core.DeferredIndex
import Vive.Core.ValueInputs

namespace Vive.Core.KeyLower

def blockName (pc : Nat) := "block_" ++ toString pc

private def wordName (slot : Nat → String) : Arg → String
  | .reg i => slot i
  | .lit v => toString v

/-- Recover an invocation from the checked positional operands. A place
    name may itself be a textual call marker such as `with` or `else`. -/
def reifyCall (slot : Nat → String) (target : String) (args : List Nat)
    (windows : List CallWindow) (grants : List String) (edge : Check.Continuation) : Vive.Source.Invocation :=
  let actuals := args.mapIdx fun position i =>
    match windows.find? (·.position == position) with
    | some w => s!"{slot i}[{wordName slot w.start},{wordName slot w.count}]"
    | none => slot i
  ⟨target, ⟨some actuals, grants⟩, edge⟩

/-- A hash into its own input first copies the word into a fresh local. -/
def snapshotName (d : Proc) (locals : List Slot) :=
  let used := Std.HashSet.ofList ((d.slots ++ locals).map (·.name))
  Identifier.fresh used.inner '_' "key_snapshot"

/-- Ordinary private workers are linkable during reconstruction.
    Native leaves such as assembly must stay private even for the recheck. -/
abbrev linkable (op : Option NativeLeaf) :=
  op matches none | some (.linked _) | some (.indirect _)

def privateLeafNames (read : String → Result CheckedProc) (named : List (ProcInstance × String)) :=
  named.filterMap fun (i,n) => do
    let q ← (read i.name).toOption
    guard (q.decl.isPrivate && !linkable q.decl.nativeLeaf)
    return n

def privateLeaves (read : String → Result CheckedProc) (named : List (ProcInstance × String)) :=
  deferredIndex fun _ => _root_.Std.HashSet.ofList (privateLeafNames read named)

/-- Every reconstructed instruction uses the same source and concrete names. -/
structure ClonePlan where
  procedure : String → Result CheckedProc
  dispatch : ProcInstance → Result ProcInstance
  symbols : InstanceNames
  privateCalls : Thunk (_root_.Std.HashSet String)
  keyName : Keys.Kind → Ty → String

abbrev ClonePlan.build (p : Checked) (named : List (ProcInstance × String))
    (keyName : Keys.Kind → Ty → String) (lookup : SourceLookup p := .indexed p) : ClonePlan :=
  { procedure := lookup.val, dispatch := p.selectMethod, symbols := .build named, keyName,
    privateCalls := privateLeaves lookup.val named }

-- An explicit source edge still needs a label after unreachable blocks
-- are dropped. Infallible edges can share the success label.
private def continuation (op : Op) (yes no : Nat) : Check.Continuation :=
  let success := blockName yes
  .branch success (if op.canTakeFailure then blockName no else success)

/-- Keep a continuation on the operation itself so another root cannot
    add a scheduler tick before its target. -/
@[noinline] def primitiveWords (line : Line) (op : Op) (yes no : Nat)
    (following : List (Instr × Nat)) : List String :=
  let raw := Check.Continuation.operationWords line.words
  let falls := following.head?.map Prod.snd == some yes
  if op.mayFail || !falls then raw ++ (continuation op yes no).words else raw

/-- Reify an instruction for rechecking. A structural key can emit
    several instructions and a temporary that snapshots its input. -/
def reifyInstruction (plan : ClonePlan) (d : Proc) (bindings : List (String × Ty))
    (locals : List Slot) (line : Line) (ins : Instr) (following : List (Instr × Nat))
    (read : Check.Ordinals d := .direct d) :
    Result (List Vive.Source.Instruction × Option (Slot × String)) :=
  let slot := fun i => (read.val i).name
  let keyTy := fun i => (read.val i).ty.subst bindings
  match ins with
  | .ret ok => pure ([.text ["return", if ok then "ok" else "err"]], none)
  | .fault => pure ([.text ["fault"]], none)
  | .jump target => pure ([.text ["jump", blockName target]], none)
  | .step op yes no => do
    let direct := fun words => Vive.Source.Instruction.text (words ++ (continuation op yes yes).words)
    let invoke := fun target args => Vive.Source.Instruction.invoke ⟨target, ⟨some args, []⟩, continuation op yes no⟩
    match op with
    | .call name types args windows =>
      let target ← plan.dispatch (ProcInstance.ofCall name types bindings)
      let some symbol := plan.symbols.lookup target | throw s!"missing procedure instance '{name}'"
      -- Stored calls can have a slot named else. Labels cannot start with @,
      -- so read the assertions without reparsing the checked edge.
      let grants := match line.words with
        | "call" :: _ :: rest => rest.filter (Vive.Source.hasMarker · '@')
        | _ => []
      pure ([.invoke (reifyCall slot symbol args windows grants (continuation op yes no))], none)
    -- Removing dead predecessors can change which word home is preferred
    -- at a join. Start from the comparison admitted in the checked frame.
    | .cmp fn a b =>
      -- Keep both operand homes when rechecking a source key guard.
      if fn == .eq && line.words.head? == some "value.eq" then
        return ([.text (primitiveWords line op yes no following)], none)
      let name := match fn with | .eq => "eq" | .lt => "lt" | .le => "le"
      pure ([.text ([name,wordName slot a,wordName slot b] ++ (continuation op yes no).words)], none)
    | .hashRef dst key =>
      let .ref t := keyTy key | throw "expected a borrowed key"
      pure ([.text ["set", slot dst, "0"], invoke (plan.keyName .hashRef t) [slot key, slot dst]], none)
    | .hash dst key =>
      let t := keyTy key
      if dst == key then
        let temp := snapshotName d locals
        pure ([.text ["set", slot dst, "0"], invoke (plan.keyName .hash t) [temp, slot dst]],
          some (({ name := temp, ty := .word } : Slot),slot key))
      else pure ([.text ["set", slot dst, "0"], invoke (plan.keyName .hash t) [slot key, slot dst]], none)
    | .choice => pure ([.text ["branch", blockName yes, blockName no]], none)
    | .equal left right =>
      let a := slot left
      let b := slot right
      if a == b then pure ([.text ["jump", blockName yes]], none)
      else if keyTy left == .word then
        pure ([.text (["value.eq",a,b] ++ (continuation op yes no).words)], none)
      else pure ([invoke (plan.keyName .equal (keyTy left)) [a,b]], none)
    | .compareKeys dst left right =>
      let t := keyTy left
      if t == .word then
        pure ([direct ["value.cmp", slot dst, slot left, slot right]], none)
      else if left == right then pure ([direct ["set", slot dst, "1"]], none)
      else pure ([.text ["set", slot dst, "1"],
        invoke (plan.keyName .compare t) [slot left, slot right, slot dst]], none)
    | .relateRefs relation dst left right =>
      let .ref t := keyTy left | throw "expected a borrowed key"
      if left == right then pure ([direct ["set", slot dst, "1"]], none)
      else pure ([.text ["set", slot dst, "1"], invoke (plan.keyName (.ofRef relation) t) [slot left, slot right, slot dst]], none)
    | .openScalar dst (.integer .set) [.endpoint upper] =>
      -- Substitute a known bound. As for other open operations, the
      -- concrete instruction reader checks the destination type.
      let value := match (keyTy dst).intDomain? with
        | some domain => toString (if upper then domain.hi else domain.lo)
        | none => line.words[2]!
      let line := {line with content := ["int.set",slot dst,value]}
      pure ([.text (primitiveWords line op yes no following)], none)
    | _ => pure ([.text (primitiveWords line op yes no following)], none)

/-- Reconstruct a concrete declaration before linking and checking the specialized program. -/
def clone (plan : ClonePlan) (nameAt : Nat → String) (at_ : ProcInstance) (ownName : String) : Result Proc := do
  let proc ← plan.procedure at_.name
  -- Reify positional instructions using their body-visible names. The
  -- declaration keeps the public names used for calls and both exits.
  let d := proc.decl
  let bindings := d.params.zip at_.types
  let concrete := fun (s : Slot) => { s with ty := s.ty.subst bindings }
  if d.nativeLeaf.isSome then
    let callback ← d.callback.mapM fun (name,types) => do
      let target ← plan.dispatch (ProcInstance.ofCall name types bindings)
      let some symbol := plan.symbols.lookup target | throw s!"missing callback instance '{name}'"
      return (symbol,[])
    let callbackIssuer? := d.callbackIssuer?.filter fun _ =>
      callback.any fun cb => plan.privateCalls.get.contains cb.1
    return {d with name := ownName, params := [], args := d.args.map concrete, callback, callbackIssuer?}
  -- The checker elaborates a map body from its declaration after linking the mapper.
  if let some spec := d.byteMap then
    let mapper := match plan.symbols.lookup ⟨spec.mapper, []⟩ with
      | some name => name
      | none => nameAt plan.symbols.entries.length
    let issuer? := spec.issuer?.filter fun _ => plan.privateCalls.get.contains mapper
    return { d with name := ownName, byteMap := some {spec with mapper,issuer?} }
  let scope := ValueInputs.bodyScope d
  let read := Check.Ordinals.shared scope
  let emit := reifyInstruction plan scope bindings (read := read)
  let leaves := plan.privateCalls
  let rec visit (pending : List (Instr × Nat)) (locals : List Slot) (labels : List (String × Nat))
      (body : Array Line) : Result (List Slot × List (String × Nat) × Array Line) := do
    let (ins,pc) :: rest := pending | return (locals,labels.reverse,body)
    let line := d.body[pc]!
    let labels := (blockName pc, body.size) :: labels
    let (instructions,extra) ← emit locals line ins rest
    let (locals,body) := match extra with
      | none => (locals,body)
      | some (fresh,source) =>
        let copy := {line with content := ["set",fresh.name,source], keySnapshot := true, resolvedCall := none}
        (locals ++ [fresh],body.push copy)
    let mut body := body
    for content in instructions do
      let resolvedCall := match content with
        | .invoke _ | .text ("call" :: _) => some []
        | .text (op :: _) =>
          if (Vive.Source.LayoutQuery.fromOp? op).isSome then
            line.resolvedCall.map fun ts => ts.map (·.subst bindings)
          else none
        | _ => none
      let source := match content with
        | .invoke call => if !line.issuers.isEmpty && leaves.get.contains call.target then line.issuers else #[]
        | _ => #[]
      body := body.push {line with content, resolvedCall, issuers := source}
    visit rest locals labels body
  let (locals,labels,body) ← visit (← proc.reachable) (d.locals.map concrete) [] #[]
  return { d with
    name := ownName
    params := []
    bounds := []
    args := d.args.map concrete
    locals := locals
    labels := labels
    body := body }

end Vive.Core.KeyLower
