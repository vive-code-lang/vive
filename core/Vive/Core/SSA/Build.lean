-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.IR
import Vive.ControlFlow

namespace Vive.Core.SSA

private inductive Definition where
  | value (v : Value)
  | copy (source : Nat)
  deriving Inhabited

private structure SiteEffects where
  reads : List Nat := []
  success : List (Nat × Definition) := []
  refusal : List (Nat × Definition) := []
  deriving Inhabited

private def SiteEffects.read (s : SiteEffects) (i : Nat) :=
  {s with reads := s.reads.insert i}

private def SiteEffects.write (s : SiteEffects) (ok : Bool) (i : Nat) (v : Definition) :=
  if ok then {s with success := (i,v) :: s.success} else {s with refusal := (i,v) :: s.refusal}

private def SiteEffects.definition (s : SiteEffects) (exit : Exit) (i : Nat) :=
  match exit with
  | .success => s.success.lookup i
  | .refusal => s.refusal.lookup i
  | .preflight => none

private def footprint (pc : Nat) (ins : Core.Instr) (promoted : Nat → Bool)
    (returns cleanup : List Nat) (calls : Signatures) (retained : String → List Nat) : SiteEffects := Id.run do
  let .step op .. := ins | return {reads := returns}
  if let .bank .cleanup := op then
    return {success := cleanup.map fun i => (i,.value .vacant)}
  if let .call name _ args windows := op then
    let formals := calls.get! name
    let kept := retained name
    let mut effects : SiteEffects := {}
    for (i,j) in args.zipIdx do
      unless promoted i do continue
      let f := formals[j]!
      if f.input then effects := effects.read i
      unless kept.contains j do
        for ok in [true,false] do
          let live := if ok then f.success else f.refusal
          effects := effects.write ok i (.value (if live then .result pc i ok else .vacant))
    for win in windows do
      for a in [win.start,win.count] do
        if let .reg i := a then
          if promoted i then effects := effects.read i
    return effects
  let value := fun i => match op with
    | .set _ (.lit n) => Definition.value (.literal n)
    | .scalar _ (.boolSet b) => Definition.value (.boolean b)
    | .set _ (.reg src) | .move src _ | .scalar _ (.copy src) =>
      if promoted src then .copy src else .value (.result pc i true)
    | _ => .value (.result pc i true)
  let slot := fun (s : SiteEffects) role i => if !promoted i then s else match role with
    | .read | .address => s.read i
    | .write => s.write true i (value i)
    | .update => (s.read i).write true i (value i)
    | .take => (s.read i).write true i (.value .vacant)
    | .clear => s.write true i (.value .vacant)
    | .actual => unreachable!
  let word := fun (s : SiteEffects) a => match a with
    | .reg i => if promoted i then s.read i else s
    | .lit _ => s
  return op.foldOperands {} slot word


private structure Predecessor where
  pc : Nat
  exit : Exit
  deriving Inhabited

private structure CFG where
  entry : Array Bool
  effects : Array SiteEffects
  predecessors : Array (List Predecessor)
  heads : Array Nat
  writes : Std.HashMap (Nat × Nat) (Array (Nat × Definition))

/-- Index local writes in source order. A use in a long basic block goes
    straight to its last definition or to the block's incoming parameter. -/
private def CFG.index (entry : Array Bool) (code : Array Core.Instr) (effects : Array SiteEffects)
    (preds : Array (List Predecessor)) : CFG := Id.run do
  let mut heads := Array.range code.size
  let mut writes := {}
  for pc in [1:code.size] do
    let [pred] := preds[pc]! | continue
    unless pred.pc+1 == pc && pred.exit == .success do continue
    let .step op .. := code[pred.pc]! | continue
    if op.canTakeFailure then continue
    let head := heads[pred.pc]!
    heads := heads.set! pc head
    for (slot,defn) in effects[pred.pc]!.success do
      writes := writes.alter (head,slot) fun old => some ((old.getD #[]).push (pred.pc,defn))
  return ⟨entry,effects,preds,heads,writes⟩

private def prior (writes : Array (Nat × Definition)) (pc : Nat) : Option (Nat × Definition) := Id.run do
  let mut first := 0
  let mut stop := writes.size
  while first < stop do
    let middle := (first+stop)/2
    if writes[middle]!.1 < pc then first := middle+1 else stop := middle
  if first == 0 then return none
  return writes[first-1]?

private structure Renaming where
  values : Values := {}
  parameters : Array Parameter := #[]

/-- Read a binding only when an operation, return or another block parameter
    needs it. Install the provisional parameter before following a backedge. -/
private partial def reaching (cfg : CFG) (pc slot : Nat) : StateM Renaming Value := do
  if let some v := (← get).values[(pc,slot)]? then return v
  let head := cfg.heads[pc]!
  if head != pc then
    let v ← match prior (cfg.writes.getD (head,slot) #[]) pc with
      | some (_, .value v) => pure v
      | some (atPC, .copy src) => reaching cfg atPC src
      | none => reaching cfg head slot
    modify fun s => {s with values := s.values.insert (pc,slot) v}
    return v
  let key := Value.param pc slot
  let preds := cfg.predecessors[pc]!
  let join := preds.length + (if pc == 0 then 1 else 0) > 1
  if join then modify fun s => {s with values := s.values.insert (pc,slot) key}
  let mut incoming := if pc == 0 then
    [(Edge.entry, if cfg.entry[slot]! then Value.input slot else .vacant)] else []
  for pred in preds do
    let value ← match cfg.effects[pred.pc]!.definition pred.exit slot with
      | some (.value v) => pure v
      | some (.copy src) => reaching cfg pred.pc src
      | none => reaching cfg pred.pc slot
    incoming := (.from pred.pc pred.exit, value) :: incoming
  let distinct := ((incoming.map Prod.snd).filter (· != key)).eraseDups
  let value := match distinct with
    | [] => if join then key else .vacant
    | [one] => one
    | _ => key
  modify fun s => ⟨s.values.insert (pc,slot) value,
    if join then s.parameters.push ⟨key,incoming⟩ else s.parameters⟩
  return value

private partial def canonical (aliases : Std.HashMap Value Value) (v : Value) : Value :=
  match aliases[v]? with
  | some other => canonical aliases other
  | none => v

/-- Fold trivial loop parameters, then share parameters with exactly the same
    ordered operands at the same block. Success and refusal remain distinct. -/
private def simplify (parameters : Array Parameter) : Std.HashMap Value Value := Id.run do
  let mut aliases := {}
  for _ in [:parameters.size+1] do
    let size := aliases.size
    let mut leaders : Std.HashMap (Nat × List Value) Value := {}
    for p in parameters do
      if aliases.contains p.value then continue
      let .param pc _ := p.value | continue
      let values := p.incoming.map (canonical aliases ·.2)
      match (values.filter (· != p.value)).eraseDups with
      | [v] => aliases := aliases.insert p.value v
      | _ =>
        if let some other := leaders[(pc,values)]? then aliases := aliases.insert p.value other
        else leaders := leaders.insert (pc,values) p.value
    if aliases.size == size then break
  return aliases

private def returnsAt (d : Proc) (words : List (Slot × Nat)) : Core.Instr → List Nat
  | .ret ok => words.filterMap fun (s,i) => if d.liveOnExit ok s then some i else none
  | _ => []

/-- Give every use and every ordinary call exit a name. A refused window
    preflight reaches its continuation with the caller's original values.
    Address-taken words stay in places for the lifetime of the procedure. -/
def build (d : Proc) (code : Array Core.Instr) (calls : Signatures := {})
    (retained : String → List Nat := fun _ => []) : Graph := Id.run do
  if code.isEmpty then return Graph.ofSites #[] #[] #[] {} calls
  let slots := d.slots.toArray
  let mut scalars := slots.map (·.ty.isScalar)
  for ins in code do
    if let .step (.borrowLocal _ i) .. := ins then scalars := scalars.setIfInBounds i false
  let promoted := fun i => scalars[i]?.getD false
  let formals := d.args.zipIdx.filter (promoted ·.2)
  let cleanup := slots.toList.zipIdx.filterMap fun (s,i) =>
    if promoted i && s.ty == .word && !(i < d.args.length && ((s.binding matches some (.value _)) ||
        d.valueInputs.contains s.name)) then some i else none
  let live := (Vive.ControlFlow.reachable code.size fun pc =>
    (Core.Instr.successors code[pc]!).filter (· < code.size)).toOption.get!
  let mut effects := #[]
  let mut preds : Array (List Predecessor) := Array.replicate code.size []
  for h : pc in [:code.size] do
    let ins := code[pc]
    if !(live[pc]?.getD false) then
      effects := effects.push {}
      continue
    effects := effects.push (footprint pc ins promoted (returnsAt d formals ins) cleanup calls retained)
    let edges := ins.edges Exit.success fun _ ok => if ok then .success else .refusal
    for (dst,exit) in edges do preds := preds.modify dst (⟨pc,exit⟩ :: ·)
    if let .step (.call _ _ _ (_ :: _)) _ no := ins then
      preds := preds.modify no (⟨pc,.preflight⟩ :: ·)
  let cfg := CFG.index (slots.map (·.live)) code effects preds
  let rename : StateM Renaming Unit := do
    for h : pc in [:effects.size] do
      for i in effects[pc].reads do discard <| reaching cfg pc i
  let mut names := (rename.run {}).2
  let aliases := simplify names.parameters
  let parameterCount := names.parameters.size
  -- A copy's defining home is usable only while it still holds that name.
  -- Query these possible residences sparsely, including joined representatives.
  let homes : StateM Renaming Unit := do
    for h : pc in [:effects.size] do
      for i in effects[pc].reads do
        if let some other := (canonical aliases (names.values.getD (pc,i) .vacant)).home? then
          if i != other then discard <| reaching cfg pc other
  names := (homes.run names).2
  let aliases := if names.parameters.size == parameterCount then aliases else simplify names.parameters
  let norm := canonical aliases
  let values := if aliases.isEmpty then names.values else names.values.map fun _ v => norm v
  let params := names.parameters.filterMap fun p =>
    if aliases.contains p.value then none
    else some {p with incoming := p.incoming.map fun (e,v) => (e,norm v)}
  let sites := code.mapIdx fun pc ins => Id.run do
    let atSlot := fun i => values.getD (pc,i) .vacant
    let use := fun i => (⟨i,atSlot i⟩ : Use)
    let info := effects[pc]!
    let result := fun ok i => (info.definition (if ok then .success else .refusal) i).map fun
      | .value v => v
      | .copy src => atSlot src
    let reachable := live[pc]?.getD false
    let binding := fun _ i => if reachable && promoted i then
      Binding.value i (if info.reads.contains i then some (atSlot i) else none) (result true i) (result false i)
      else .place ⟨i⟩
    let word := fun (a : Arg) => match a with
      | .reg i => if reachable && promoted i then Word.use (atSlot i) else .load ⟨i⟩
      | .lit n => .literal n
    match ins with
    | .step op yes no =>
      let results := (info.success ++ info.refusal).filterMap fun (_,defn) => match defn with
        | .value v@(.result ..) => some v
        | _ => none
      let homes := info.reads.map fun i => (atSlot i,i)
      return ⟨.step (op.mapOperands binding word) yes no, homes, [], results⟩
    | .jump dst => return ⟨.jump dst, [], [], []⟩
    | .ret ok => return ⟨.ret ok, info.reads.map (fun i => (atSlot i,i)), (returnsAt d formals ins).map use, []⟩
    | .fault => return ⟨.fault, [], [], []⟩
  return Graph.ofSites sites cfg.heads params values calls

end Vive.Core.SSA
