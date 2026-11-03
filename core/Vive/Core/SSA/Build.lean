-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Substitution
import Vive.Core.ValueInputs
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


private structure CFG where
  entry : Array Bool
  effects : Array SiteEffects
  predecessors : Array (List Edge)
  heads : Array Nat
  writes : Array (Array (Nat × Definition))

/-- Index each straight-line definition once, in source order for its slot. -/
private def CFG.index (entry : Array Bool) (code : Array Core.Instr) (effects : Array SiteEffects)
    (preds : Array (List Edge)) : CFG := Id.run do
  let mut heads := Array.range code.size
  let mut writes := Array.replicate entry.size #[]
  for pc in [1:code.size] do
    let [.from prev .success] := preds[pc]! | continue
    unless prev+1 == pc do continue
    let .step op .. := code[prev]! | continue
    if op.canTakeFailure then continue
    let head := heads[prev]!
    heads := heads.set! pc head
    for (slot,defn) in effects[prev]!.success do
      writes := writes.modify slot (·.push (prev,defn))
  return ⟨entry,effects,preds,heads,writes⟩

/-- Find the last write before a use, within its own basic block. -/
private def CFG.localWrite? (cfg : CFG) (head pc slot : Nat) : Option (Nat × Definition) := Id.run do
  let writes := cfg.writes[slot]!
  let mut lo := 0
  let mut hi := writes.size
  while lo < hi do
    let mid := (lo+hi)/2
    if writes[mid]!.1 < pc then lo := mid+1 else hi := mid
  if lo == 0 then return none
  let previous := writes[lo-1]!
  return if head ≤ previous.1 then some previous else none

private structure Renaming (s : Type) where
  cfg : CFG
  values : ST.Ref s Values
  parameters : ST.Ref s (Array Parameter)

/-- Memoize demanded bindings in place. Install a join's provisional name
    before following its backedges. Single predecessors forward directly. -/
private partial def Renaming.read (r : Renaming s) (pc slot : Nat) : ST s Value := do
  if let some v := (← r.values.get).lookup pc slot then return v
  let head := r.cfg.heads[pc]!
  let fromEdge : Edge → ST s Value
    | .entry => pure (if r.cfg.entry[slot]! then .input slot else .vacant)
    | .from prev exit => match r.cfg.effects[prev]!.definition exit slot with
      | some (.value v) => pure v
      | some (.copy src) => Renaming.read r prev src
      | none => Renaming.read r prev slot
  let v ← if head != pc then
    match r.cfg.localWrite? head pc slot with
    | some (_, .value v) => pure v
    | some (atPC, .copy src) => Renaming.read r atPC src
    | none => Renaming.read r head slot
  else match r.cfg.predecessors[pc]! with
    | [] => pure .vacant
    | [edge] => fromEdge edge
    | edges => do
      let key := Value.param pc slot
      r.values.modify (·.record pc slot key)
      let incoming ← edges.foldlM (init := []) fun rows edge => do
        return (edge, ← fromEdge edge) :: rows
      r.parameters.modify (·.push ⟨key,incoming⟩)
      pure ((key.commonIncoming? (incoming.map Prod.snd)).getD key)
  r.values.modify (·.record pc slot v)
  return v

private def returnsAt (d : Proc) (words : List (Slot × Nat)) : Core.Instr → List Nat
  | .ret ok => words.filterMap fun (s,i) => if d.liveOnExit ok s then some i else none
  | _ => []

/-- Give every use and every ordinary call exit a name. A refused window
    preflight reaches its continuation with the caller's original values.
    Address-taken words stay in places for the lifetime of the procedure. -/
def build (d : Proc) (code : Array Core.Instr) (calls : Signatures := {})
    (retained : String → List Nat := fun _ => []) : Graph := runST fun s => do
  if code.isEmpty then return Graph.ofSites #[] #[] #[] #[] calls
  let slots := d.slots.toArray
  let mut scalars := slots.map (·.ty.isScalar)
  for ins in code do
    if let .step (.borrowLocal _ i) .. := ins then scalars := scalars.setIfInBounds i false
  let promoted := fun i => scalars[i]?.getD false
  let formals := d.args.zipIdx.filter (promoted ·.2)
  let cleanup := slots.toList.zipIdx.filterMap fun (s,i) =>
    if promoted i && s.ty == .word && !ValueInputs.retained d i then some i else none
  let live := (Vive.ControlFlow.reachable code.size fun pc =>
    (Core.Instr.successors code[pc]!).filter (· < code.size)).toOption.get!
  let mut effects := #[]
  let mut preds : Array (List Edge) := Array.replicate code.size []
  for h : pc in [:code.size] do
    let ins := code[pc]
    if !(live[pc]?.getD false) then
      effects := effects.push {}
      continue
    effects := effects.push (footprint pc ins promoted (returnsAt d formals ins) cleanup calls retained)
    let edges := ins.edges Exit.success fun _ ok => if ok then .success else .refusal
    for (dst,exit) in edges do preds := preds.modify dst (.from pc exit :: ·)
    if let .step (.call _ _ _ (_ :: _)) _ no := ins then
      preds := preds.modify no (.from pc .preflight :: ·)
  preds := preds.modify 0 (.entry :: ·)
  let cfg := CFG.index (slots.map (·.live)) code effects preds
  let names : Renaming s := ⟨cfg, ← ST.mkRef (Array.replicate code.size {}), ← ST.mkRef #[]⟩
  for h : pc in [:effects.size] do
    for i in effects[pc].reads do discard <| names.read pc i
  let parameters ← names.parameters.get
  let aliases := ({} : Substitution).simplify parameters
  -- A copy's defining home is usable only while it still holds that name.
  for h : pc in [:effects.size] do
    for i in effects[pc].reads do
      if let some other := (aliases.resolve (((← names.values.get).lookup pc i).getD .vacant)).home? then
        if i != other then discard <| names.read pc other
  let allParams ← names.parameters.get
  let aliases := if allParams.size == parameters.size then aliases else ({} : Substitution).simplify allParams
  let norm := aliases.resolve
  let raw ← names.values.get
  let values := if aliases.isEmpty then raw else raw.map fun row => row.map fun _ v => norm v
  let params := if aliases.isEmpty then allParams else allParams.filterMap fun p =>
    if aliases.contains p.value then none
    else some {p with incoming := p.incoming.map fun (e,v) => (e,norm v)}
  let sites := code.mapIdx fun pc ins => Id.run do
    let row := values[pc]!
    let atSlot := fun i => row.getD i .vacant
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
      let homes := info.reads.map fun i =>
        let v := atSlot i
        let home := v.home?.filter fun j => j == i || row[j]? == some v
        (v,home.getD i)
      return ⟨.step (op.mapOperands binding word) yes no, homes, [], results⟩
    | .jump dst => return ⟨.jump dst, [], [], []⟩
    | .ret ok => return ⟨.ret ok, info.reads.map (fun i => (atSlot i,i)), (returnsAt d formals ins).map use, []⟩
    | .fault => return ⟨.fault, [], [], []⟩
  return Graph.ofSites sites cfg.heads params values calls

end Vive.Core.SSA
