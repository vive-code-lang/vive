-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.SSA.Homes
import Vive.Core.SSA.Joins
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

private def footprint (pc : Nat) (ins : Core.Instr)
    (returns : List Nat) (cleanup : Thunk (List Nat)) (calls : Signatures) (retained : String → List Nat) : SiteEffects := Id.run do
  let .step op .. := ins | return {reads := returns}
  if let .bank .cleanup := op then
    return {success := cleanup.get.map fun i => (i,.value .vacant)}
  if let .call name _ args windows := op then
    let formals := calls.get! name
    let kept := retained name
    let mut effects : SiteEffects := {}
    for (i,j) in args.zipIdx do
      let f := formals[j]!
      if f.input then effects := effects.read i
      unless f.sharedReference || kept.contains j do
        for ok in [true,false] do
          let live := f.occupied (if ok then .success else .refusal)
          effects := effects.write ok i (.value (if live then .result pc i ok else .vacant))
    for win in windows do
      for a in [win.start,win.count] do
        if let .reg i := a then effects := effects.read i
    return effects
  let value := fun i => match op with
    | .set _ (.lit n) => Definition.value (.literal n)
    | .scalar _ (.boolSet b) => Definition.value (.boolean b)
    | .set _ (.reg src) | .move src _ | .scalar _ (.copy src) => .copy src
    | _ => .value (.result pc i true)
  let slot := fun (s : SiteEffects) role i => match role with
    | .read | .address => s.read i
    | .write => s.write true i (value i)
    | .update => (s.read i).write true i (value i)
    | .take => (s.read i).write true i (.value .vacant)
    | .clear => s.write true i (.value .vacant)
    | .actual => unreachable!
  let word := fun (s : SiteEffects) a => match a with
    | .reg i => s.read i
    | .lit _ => s
  return op.foldOperands {} slot word


private structure CFG where
  entry : Array Bool
  fixedInputs : Array Bool
  effects : Array SiteEffects
  predecessors : Array (List Edge)
  sharedIncoming : Array Edge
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
  let mut fixed := entry
  for e in effects do
    for (i,_) in e.success do fixed := fixed.set! i false
    for (i,_) in e.refusal do fixed := fixed.set! i false
  -- Collapse maximal single-predecessor paths that contain no write on
  -- either edge. A writable site stops the shortcut for every home.
  let mut incoming := Array.replicate code.size Edge.entry
  for h : pc in [:code.size] do
    let [edge] := preds[pc]! | continue
    let earlier := match edge with
      | .from prev _ =>
        if prev < pc && effects[prev]!.success.isEmpty && effects[prev]!.refusal.isEmpty &&
            (preds[prev]! matches [_]) then incoming[prev]! else edge
      | .entry => edge
    incoming := incoming.set! pc earlier
  return ⟨entry,fixed,effects,preds,incoming,heads,writes⟩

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
  parameters : ST.Ref s Parameter.Batch
  edges : Array (List Edge × Nat)
  order : edges = cfg.predecessors.map (fun es => (es.reverse,es.length))

private theorem Renaming.plan (r : Renaming s) (pc : Nat) (rows : List (Edge × Value))
    (read : rows.map Prod.fst = r.cfg.predecessors[pc]!.reverse) :
    r.edges[pc]! = (rows.map Prod.fst,rows.length) := by
  have length : r.cfg.predecessors[pc]!.length = rows.length := by simpa using (congrArg List.length read).symm
  rw [read,←length,r.order]
  simp only [getElem!_def,Array.getElem?_map]
  cases r.cfg.predecessors[pc]? <;> rfl

/-- Memoize demanded bindings in place. Install a join's provisional name
    before following its backedges. Single predecessors forward directly. -/
private partial def Renaming.read (r : Renaming s) (pc slot : Nat) : ST s Value := do
  if r.cfg.fixedInputs[slot]! then return .input slot
  if let some v := (← r.values.get)[pc]![slot]? then return v
  let head := r.cfg.heads[pc]!
  let fromEdge : Edge → ST s Value := fun first => do
    let mut edge := first
    repeat
      match edge with
      | .entry => return if r.cfg.entry[slot]! then .input slot else .vacant
      | .from prev exit =>
        match r.cfg.effects[prev]!.definition exit slot with
        | some (.value v) => return v
        | some (.copy src) => return ← Renaming.read r prev src
        | none =>
          -- An incoming operand can cross many unchanged edges. Only joins
          -- and actual IR uses need a binding in the persistent SSA table.
          let head := r.cfg.heads[prev]!
          if let some v := (← r.values.get)[prev]![slot]? then return v
          if head != prev then
            match r.cfg.localWrite? head prev slot with
            | some (_, .value v) => return v
            | some (atPC, .copy src) => return ← Renaming.read r atPC src
            | none => pure ()
          match r.cfg.predecessors[head]! with
          | [_] => edge := r.cfg.sharedIncoming[head]!
          | _ => return ← Renaming.read r head slot
    return .vacant
  let v ← if head != pc then
    match r.cfg.localWrite? head pc slot with
    | some (_, .value v) => pure v
    | some (atPC, .copy src) => Renaming.read r atPC src
    | none => Renaming.read r head slot
  else match order : r.cfg.predecessors[pc]! with
    | [] => pure .vacant
    | [edge] => fromEdge edge
    | edges => do
      let key := Value.param pc slot
      r.values.modify (·.record pc slot key)
      let incoming ← Parameter.rows fromEdge edges
      let plan := r.edges[pc]!
      have exact_ := r.plan pc incoming.val (by rw [order]; exact incoming.property)
      r.parameters.modify (·.push key plan incoming.val exact_)
      pure ((key.commonIncoming? (incoming.val.map Prod.snd)).getD key)
  r.values.modify (·.record pc slot v)
  return v

-- The operand traversal specializes at each opcode. Keep reaching-definition
-- lookups shared across its arms.
@[noinline] private def SiteEffects.bindSlot (info : SiteEffects) (fixed : Array Bool)
    (row : Std.TreeMap Nat Value) (reachable : Bool) (_role : IR.Role) (i : Nat) : Binding :=
  let atSlot := fun slot => (valueIn fixed row slot).getD .vacant
  let result := fun ok => (info.definition (if ok then .success else .refusal) i).map fun
    | .value v => v
    | .copy src => atSlot src
  if reachable then
    .value i (if info.reads.contains i then some (atSlot i) else none) (result true) (result false)
  else .place ⟨i⟩

private def SiteEffects.bindHome (info : SiteEffects) (fixed : Array Bool) (row : Std.TreeMap Nat Value)
    (live : Bool) (permit : Naming) (role : IR.Role) (i : Nat) : Binding :=
  (info.bindSlot fixed row live role i).atHome permit role

private theorem SiteEffects.original {info : SiteEffects} : (info.bindSlot fixed row live role i).home = i := by
  cases live <;> rfl

private theorem SiteEffects.originalHome {info : SiteEffects} : (info.bindHome fixed row live perm role i).home = i :=
  Binding.original.trans SiteEffects.original

private def nameValues (cfg : CFG) (size : Nat) : Values × Parameter.Batch := runST fun s => do
  let effects := cfg.effects
  let names : Renaming s := ⟨cfg, ← ST.mkRef (Array.replicate size {}), ← ST.mkRef Parameter.Batch.empty,
    cfg.predecessors.map (fun es => (es.reverse, es.length)),rfl⟩
  -- Only copies and block parameters can acquire a different storage home.
  -- Remember those uses in source order while their definitions are in hand.
  let mut homeUses := #[]
  for h : pc in [:effects.size] do
    for i in effects[pc].reads do
      let v ← names.read pc i
      if (v matches .param ..) || v.home?.any (· != i) then
        homeUses := homeUses.push (pc,i,v)
  let parameters := (← names.parameters.get).val
  let aliases := ({} : Substitution).simplify parameters
  for (pc,i,v) in homeUses do
    let value := if aliases.isEmpty then v else aliases.resolve v
    if let some other := value.home? then
      if i != other then discard <| names.read pc other
  let allParams ← names.parameters.get
  let aliases := if allParams.val.size == parameters.size then aliases else ({} : Substitution).simplify allParams.val
  let norm := aliases.resolve
  let raw ← names.values.get
  let values := if aliases.isEmpty then raw else raw.map fun row => row.map fun _ v => norm v
  let params := if aliases.isEmpty then allParams else allParams.rename aliases.contains norm
  return (values, params)

private def assignedHomes (fixed : Array Bool) (row : Std.TreeMap Nat Value) (info : SiteEffects) (snapshot : Bool) :=
  let lookup := valueIn fixed row
  info.reads.map fun i =>
    let v := (lookup i).getD .vacant
    let home := if snapshot then none else v.home?.filter fun j => j == i || lookup j == some v
    (v,home.getD i)

/-- A child loan is indexed by its two coordinate slots. When one SSA
    value occurs at distinct coordinates, use the explicit places. -/
private def namedWords (fixed : Array Bool) (row : Std.TreeMap Nat Value) (homes : List (Value × Nat))
    (reachable snapshot : Bool) (op : Op) : Bool :=
  if snapshot then match op with
    | .openSlice _ 0 (.reg first) (.reg count) =>
      let same := fun i => (homes.lookup ((valueIn fixed row i).getD .vacant)).get! == i
      reachable && same first && same count
    | _ => reachable
  else reachable

private def assign (layout : Array Slot) (fixed : Array Bool) (returns : Core.Instr → List Nat) (row : Std.TreeMap Nat Value)
    (info : SiteEffects) (reachable snapshot : Bool) (ins : Core.Instr) : Site := Id.run do
  let lookup := valueIn fixed row
  let atSlot := fun i => (lookup i).getD .vacant
  let use := fun i => (⟨i,atSlot i⟩ : Use)
  match ins with
  | .step op yes no =>
    let results := (info.success ++ info.refusal).filterMap fun (_,defn) => match defn with
      | .value v@(.result ..) => some v
      | _ => none
    let homes := assignedHomes fixed row info snapshot
    let active := namedWords fixed row homes reachable snapshot op
    let binding := info.bindHome fixed row reachable (nameable layout homes)
    let word := bindWord fixed row (selectWords active layout homes)
    return ⟨.step (op.mapOperands binding word) yes no, homes, [], results⟩
  | .jump dst => return ⟨.jump dst, [], [], []⟩
  | .ret ok => return ⟨.ret ok, info.reads.map (fun i => (atSlot i,i)), (returns ins).map use, []⟩
  | .fault => return ⟨.fault, [], [], []⟩

/-- Host indexing keeps the receiver's address for loan provenance.
Read the extent from that same home so its guard refers to the descriptor
that the access will actually use. -/
private def preserveHome (children : Bool) (body : Array Line) (slots : Array Slot) (pc : Nat) : Core.Instr → Bool
  | .step (.openSlice _ 0 (.reg _) (.reg _)) .. => children
  | .step (.set ..) .. => body[pc]?.any (·.keySnapshot)
  | .step (.len _ i) .. => slots[i]?.any (fun s => s.ty.hostElement?.isSome)
  | _ => false

private def assemble (layout : Array Slot) (preserve : Nat → Core.Instr → Bool) (cfg : CFG) (live : Array Bool) (returns : Core.Instr → List Nat)
    (code : Array Core.Instr) (calls : Signatures) : Graph :=
  let named := nameValues cfg code.size
  let sites := code.mapIdx fun pc ins =>
    assign layout cfg.fixedInputs returns named.1[pc]! cfg.effects[pc]! (live[pc]?.getD false) (preserve pc ins) ins
  Graph.ofSites sites cfg.heads named.2.val named.1 calls cfg.fixedInputs

/-- Name slot contents independently of their storage. An address operand
    observes those contents in its original home. A declined preflight keeps
    every incoming value, including the caller's loans. -/
def build (d : Proc) (code : Array Core.Instr) (calls : Signatures := {})
    (retained : String → List Nat := fun _ => []) : Graph := Id.run do
  if code.isEmpty then return Graph.ofSites #[] #[] #[] #[] calls
  let slots := d.slots.toArray
  let formals := d.args.zipIdx
  let onExit := fun ok => Thunk.mk fun _ => formals.filterMap fun (s,i) =>
    if d.liveOnExit ok s then some i else none
  let onSuccess := onExit true
  let onRefusal := onExit false
  let returns : Core.Instr → List Nat := fun
    | .ret true => onSuccess.get | .ret false => onRefusal.get | _ => []
  let cleanup := Thunk.mk fun _ => slots.toList.zipIdx.filterMap fun (s,i) =>
    if (s.ty == .word || s.ty == .owner) && !ValueInputs.retained d i then some i else none
  let live := (Vive.ControlFlow.reachable code.size fun pc =>
    (Core.Instr.successors code[pc]!).filter (· < code.size)).toOption.get!
  let cfg := Id.run do
    let mut effects := #[]
    let mut preds : Array (List Edge) := Array.replicate code.size []
    for h : pc in [:code.size] do
      let ins := code[pc]
      if !(live[pc]?.getD false) then
        effects := effects.push {}
        continue
      effects := effects.push (footprint pc ins (returns ins) cleanup calls retained)
      for (dst,exit) in successors ins do preds := preds.modify dst (.from pc exit :: ·)
    return CFG.index (slots.map (·.live)) code effects (preds.modify 0 (.entry :: ·))
  return assemble slots (preserveHome (!d.childWindows.isEmpty) d.body slots) cfg live returns code calls

private theorem signature_read (pc : Nat) (ins : Core.Instr) (a b : Signatures)
    (same : ∀ name ts args windows yes no, ins = .step (.call name ts args windows) yes no → a.get! name = b.get! name) :
    footprint pc ins returns cleanup a retained = footprint pc ins returns cleanup b retained := by
  cases ins <;> try rfl
  rename_i op _ _
  cases op <;> try rfl
  case call name _ _ _ =>
    have eq : a.get! name = b.get! name := same _ _ _ _ _ _ rfl
    simp only [footprint,eq]

/-- The allocated frame depends on the signatures of physical call
    targets. Other declarations may be added, removed or reordered. -/
theorem build_frame_congr (a b : Signatures) (d : Proc) (code : Array Core.Instr) (retained)
    (same : ∀ (pc : Nat) name ts args windows yes no,
      code[pc]? = some (.step (.call name ts args windows) yes no) → a.get! name = b.get! name) :
    (build d code a retained).frame = (build d code b retained).frame := by
  have read (pc : Nat) (h : pc < code.size) (returns cleanup) :
      footprint pc code[pc] returns cleanup a retained = footprint pc code[pc] returns cleanup b retained :=
    signature_read _ _ _ _ fun _ _ _ _ _ _ hit => same pc _ _ _ _ _ _ (Array.getElem?_eq_some_iff.mpr ⟨h,hit⟩)
  simp only [build,read]
  split <;> rfl

/-- A source step encodes a register argument using its site's value
    row and retains each slot's original storage index in its binding. -/
def Encodes (g : Graph) (code : Array Core.Instr) :=
  ∀ (pc : Nat) op y n, code[pc]? = some (.step op y n) →
    ∃ (site : Site) (s : IR.Role → Nat → Binding) (live : Naming),
      g.sites[pc]? = some site ∧ (∀ r i, (s r i).home = i) ∧
      site.instruction = .step (op.mapOperands s (bindWord g.fixedInputs g.values[pc]! live)) y n

def Graph.Generated (g : Graph) := ∀ param ∈ g.parameters, Parameter.Built param

private theorem generated_assembly : (assemble layout preserve cfg live returns code calls).Generated :=
  (nameValues cfg code.size).2.property

theorem generated (d : Proc) (code : Array Core.Instr) (calls : Signatures) (retained : String → List Nat) :
    (build d code calls retained).Generated := by
  unfold build
  dsimp only
  split
  · simp [Graph.Generated,Id.run,Graph.ofSites]
  · exact generated_assembly

private theorem assemble_encodes : Encodes (assemble layout preserve cfg live returns code calls) code := by
  intro pc op y n hit
  let row := (nameValues cfg code.size).1[pc]!
  let active := live[pc]?.getD false
  let make := fun (i : Nat) ins => assign layout cfg.fixedInputs returns (nameValues cfg code.size).1[i]!
    cfg.effects[i]! (live[i]?.getD false) (preserve i ins) ins
  let lock := preserve pc (.step op y n)
  let homes := assignedHomes cfg.fixedInputs row cfg.effects[pc]! lock
  let allowed := namedWords cfg.fixedInputs row homes active lock op
  let binding := cfg.effects[pc]!.bindHome cfg.fixedInputs row active (nameable layout homes)
  refine ⟨make pc (.step op y n),binding,selectWords allowed layout homes,?_,?_,rfl⟩
  · change (code.mapIdx make)[pc]? = _
    rw [Array.getElem?_mapIdx,hit]; rfl
  intro r i
  exact SiteEffects.originalHome

theorem build_encodes (d : Proc) (code : Array Core.Instr) (calls : Signatures)
    (retained : String → List Nat) : Encodes (build d code calls retained) code := by
  unfold build
  split
  · rename_i empty
    have eq : code = #[] := by simpa using empty
    subst code
    intro pc op y n hit
    simp at hit
  exact assemble_encodes

private theorem assigned_keys (fixed : Array Bool) (row : Std.TreeMap Nat Value) (info : SiteEffects) (snapshot : Bool) :
    Representatives (keyAt fixed row) (assignedHomes fixed row info snapshot) := by
  intro v j found
  obtain ⟨i,_,pair⟩ := List.mem_map.mp found
  let key := keyAt fixed row
  let choose := (key i).home?.filter fun home => home == i || valueIn fixed row home == some (key i)
  change (key i,(if snapshot then none else choose).getD i) = (v,j) at pair
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  cases snapshot <;> try rfl
  change key (choose.getD i) = key i
  cases h : choose
  · rfl
  rename_i home
  obtain ⟨_,test⟩ := Option.filter_eq_some.mp h
  rcases Bool.or_eq_true_iff.mp test with eq | same
  · simp [eq_of_beq eq]
  change (valueIn fixed row home).getD .vacant = key i
  rw [eq_of_beq same]; rfl

private theorem assign_keys (ins : Core.Instr) :
    Representatives (keyAt fixed row) (assign layout fixed returns row info live snapshot ins).homes := by
  cases ins
  case step => exact assigned_keys _ _ _ _
  case ret =>
    intro v j found
    obtain ⟨i,_,pair⟩ := List.mem_map.mp found
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    rfl
  all_goals intro _ _ found; exact (List.not_mem_nil found).elim

private theorem SiteEffects.selects (info : SiteEffects) (site : Site) :
    Selects (keyAt fixed row) site.homes
      (fun i => site.lowerBinding .read (info.bindHome fixed row live (nameable layout site.homes) .read i)) := by
  intro i
  cases live
  · exact .inl rfl
  simp only [SiteEffects.bindHome,SiteEffects.bindSlot,if_true]
  split <;> try exact .inl rfl
  simp only [Binding.atHome]
  split
  · exact .inr (lookup_home (by assumption))
  exact .inl rfl

private theorem assign_reads :
    ∃ r : ReadMap, Selection layout (keyAt fixed row) (assign layout fixed returns row info reachable snapshot ins).homes r ∧
      (assign layout fixed returns row info reachable snapshot ins).lower = r.instruction ins := by
  cases ins <;> try exact ⟨⟨id,id⟩,Selection.identity _ _ (assign_keys _),rfl⟩
  rename_i op y n
  let site := assign layout fixed returns row info reachable snapshot (.step op y n)
  let active := namedWords fixed row site.homes reachable snapshot op
  let permit := selectWords active layout site.homes
  let binding := info.bindHome fixed row reachable (nameable layout site.homes)
  let word := bindWord fixed row permit
  let r : ReadMap := ⟨fun i => site.lowerBinding .read (binding .read i),wordHome site fixed row permit⟩
  have slots : (fun role i => site.lowerBinding role (binding role i)) = r.operand := by
    funext role i
    cases role <;> first | rfl | exact SiteEffects.originalHome
  have words : site.lowerWord ∘ word = r.argument := word_lower _
  refine ⟨r,⟨⟨?_,words_type site⟩,assign_keys _,info.selects site,selects_word site⟩,?_⟩
  · intro i
    exact (binding_type site _).trans (congrArg (ReadMap.typeAt layout) SiteEffects.original)
  change IR.Instruction.step ((op.mapOperands binding word).mapOperands site.lowerBinding site.lowerWord) y n = _
  rw [Operation.mapOperands_comp,slots,words]
  rfl

private theorem assemble_selects : (assemble layout preserve cfg live returns code calls).Selects layout code := by
  intro pc
  let named := nameValues cfg code.size
  let key := keyAt cfg.fixedInputs named.1[pc]!
  let make := fun (pc : Nat) ins => assign layout cfg.fixedInputs returns named.1[pc]! cfg.effects[pc]! (live[pc]?.getD false)
    (preserve pc ins) ins
  change ∃ r : ReadMap, Selection layout key (((code.mapIdx make)[pc]?.map (·.homes)).getD []) r ∧
    ((code.mapIdx make).map Site.lower)[pc]? = _
  simp only [Array.getElem?_map,Array.getElem?_mapIdx]
  cases code[pc]? with
  | none => exact ⟨⟨id,id⟩,Selection.identity _ _ (by simp [Representatives]),rfl⟩
  | some ins =>
    obtain ⟨r,selected,bound⟩ : ∃ r : ReadMap, Selection layout key (make pc ins).homes r ∧
      (make pc ins).lower = r.instruction ins := assign_reads
    exact ⟨r,selected,congrArg some bound⟩

/-- The frame executes each source instruction at homes selected by its own
    SSA table. All selected homes represent the original value's key. -/
theorem build_selects (d : Proc) (code : Array Core.Instr) (calls : Signatures)
    (retained : String → List Nat) : (build d code calls retained).Selects d.slots.toArray code := by
  unfold build
  split
  · rename_i empty
    have eq : code = #[] := by simpa using empty
    subst code
    intro pc
    exact ⟨⟨id,id⟩,Selection.identity _ _ (by simp [Representatives,Id.run,Graph.ofSites]),by simp [Id.run,Graph.ofSites]⟩
  exact assemble_selects

/-- Every selected read has its declared type in the original frame.
    This law also holds for instructions on a suppressed edge. -/
theorem build_typed_reads (d : Proc) (code : Array Core.Instr) (calls : Signatures)
    (retained : String → List Nat) (pc : Nat) :
    ∃ r : ReadMap, r.Typed d.slots.toArray ∧ (build d code calls retained).frame[pc]? = code[pc]?.map r.instruction := by
  obtain ⟨r,sel,eq⟩ := build_selects d code calls retained pc
  exact ⟨r,sel.typed,eq⟩

theorem build_reads (d : Proc) (code : Array Core.Instr) (calls : Signatures)
    (retained : String → List Nat) (pc : Nat) :
    ∃ r : ReadMap, (build d code calls retained).frame[pc]? = code[pc]?.map r.instruction := by
  obtain ⟨r,_,code⟩ := build_typed_reads d code calls retained pc
  exact ⟨r,code⟩

private theorem assign_child (info : SiteEffects) (fixed : Array Bool) (row : Std.TreeMap Nat Value) (seen : Bool)
    (returns : Core.Instr → List Nat) :
    let op : Core.Op := .openSlice dst 0 (.reg first) (.reg count)
    (assign layout fixed returns row info seen true (.step op y n)).lower = .step op y n := by
  let op : Core.Op := .openSlice dst 0 (.reg first) (.reg count)
  let site := assign layout fixed returns row info seen true (.step op y n)
  let named := namedWords fixed row site.homes seen true op
  let available := selectWords named layout site.homes
  let home := fun i => site.homeOf ((valueIn fixed row i).getD .vacant)
  have identity_ (i : Nat) (keep : named → home i = i) :
      site.lowerWord (bindWord fixed row available (.reg i)) = .reg i := by
    simp only [bindWord,available,selectWords]
    split
    · rename_i allowed
      exact congrArg (fun j => (.reg j : Arg)) (keep (Bool.and_eq_true_iff.mp allowed).1)
    · rfl
  have both : named → home first = first ∧ home count = count := by
    change (seen && home first == first && home count == count) = true → _
    simp only [Bool.and_eq_true,beq_iff_eq]
    exact fun h => ⟨h.1.2,h.2⟩
  let binding := info.bindHome fixed row seen (nameable layout site.homes)
  change IR.Instruction.step (Operation.openSlice (binding .write dst).home (binding .address 0).home
    (site.lowerWord (bindWord fixed row available (.reg first))) (site.lowerWord (bindWord fixed row available (.reg count)))) y n = _
  rw [identity_ first (fun h => (both h).1),identity_ count (fun h => (both h).2)]
  cases seen <;> rfl

private theorem assemble_child {pc : Nat} (hit : code[pc]? = some (.step (.openSlice dst 0 (.reg i) (.reg j)) y n)) :
    (assemble slots (preserveHome true body slots) cfg live returns code calls).frame[pc]? =
      some (.step (.openSlice dst 0 (.reg i) (.reg j)) y n) := by
  let named := nameValues cfg code.size
  let make := fun pc ins => assign slots cfg.fixedInputs returns named.1[pc]! cfg.effects[pc]! (live[pc]?.getD false)
    (preserveHome true body slots pc ins) ins
  change ((code.mapIdx make).map Site.lower)[pc]? = _
  rw [Array.getElem?_map,Array.getElem?_mapIdx,hit]
  exact congrArg some (assign_child _ _ _ _ _)

/-- The register pair designating a borrowed child keeps its lexical
    identity through allocation, including aliases of by-value inputs. -/
def RetainsCoordinates (src dst : Array Core.Instr) :=
  ∀ (pc : Nat) d i j y n, src[pc]? = some (.step (.openSlice d 0 (.reg i) (.reg j)) y n) →
    dst[pc]? = some (.step (.openSlice d 0 (.reg i) (.reg j)) y n)

theorem build_children (some_ : d.childWindows ≠ []) : RetainsCoordinates code (build d code calls retained).frame := by
  have on : (!d.childWindows.isEmpty) = true := by simp [some_]
  intro pc dst i j y n hit
  simp only [build,on]
  split
  · rename_i empty
    have eq : code = #[] := by simpa using empty
    simp [eq] at hit
  exact assemble_child hit

end Vive.Core.SSA

namespace Vive.Core

def CheckedProc.ofFrame (decl : Proc) (code : Array Instr) (cleanup : Cleanup)
    (occupancy : Array Occupancy := #[]) (calls : SSA.Signatures := {}) : CheckedProc :=
  ⟨decl, SSA.build decl code calls, cleanup, occupancy, [], false⟩

def CheckedProc.ofCode (decl : Proc) (code : Array Instr) (unwind : Array (List Nat) := #[])
    (occupied : Array Nat := #[]) (calls : SSA.Signatures := {}) : CheckedProc :=
  .ofFrame decl code (.explicit unwind) (occupied.map Occupancy.narrow) calls

/-- A control-flow or operand edit creates a new graph with new SSA bindings.
    Certificates remain indexed by the exact checked procedure they describe. -/
def CheckedProc.withCode (p : CheckedProc) (code : Array Instr)
    (retained : String → List Nat := fun _ => []) : CheckedProc :=
  {p with graph := SSA.build p.decl code p.graph.calls retained, excludesExplicitFault := false}

/-- Targets that do not execute ISA instructions take the unchanged refusal
    exit. Native optimization keeps the original opaque effect boundary. -/
def CheckedProc.declineAssembly (proc : CheckedProc) : CheckedProc :=
  match proc.decl.nativeLeaf with
  | some (.assembly _) =>
    let decl := {proc.decl with nativeLeaf := none}
    let live := decl.args.zipIdx.foldl (fun mask (s,i) => if s.live then mask ||| (1 <<< i) else mask) (0 : Nat)
    CheckedProc.ofCode decl #[.ret false] #[[]] #[live] proc.graph.calls
  | _ => proc

def Checked.declineAssembly (p : Checked) : Checked :=
  {p with procs := p.procs.map CheckedProc.declineAssembly}

end Vive.Core

namespace Vive.Core.SSA

/-- SSA construction inspects source rows only for the key-snapshot
    home at a given PC. Other retained syntax can be re-expressed. -/
theorem build_metadata (d : Proc) (body : Array Line)
    (keys : ∀ pc : Nat, body[pc]?.any (·.keySnapshot) = d.body[pc]?.any (·.keySnapshot))
    (code : Array Core.Instr) (calls : Signatures) (retained : String → List Nat) :
    build {d with body} code calls retained = build d code calls retained := by
  have preserved (children slots) : preserveHome children body slots = preserveHome children d.body slots := by
    funext pc instr
    unfold preserveHome
    split <;> first | exact keys pc | rfl
  simp only [build,preserved]
  rfl

end Vive.Core.SSA
