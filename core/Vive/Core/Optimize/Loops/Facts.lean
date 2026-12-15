-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.PartitionPoint
import Vive.Analysis.Postorder
import Vive.Core.Optimize.Loops.Effects
import Vive.Core.Optimize.Loops.Linear
import Vive.Core.Optimize.IndexedAccess
import Vive.Core.StoredWordPlan
import Vive.Core.SlotTable

namespace Vive.Core.Loops

/-- A natural loop, including all of its children, occupies one
    interval in rank order. Keep original PCs for source-order readers. -/
private abbrev Sites := Array (Nat × Nat)

private def Sites.build (info : Info p) (pcs : Array Nat) : Sites :=
  if pcs.isEmpty then #[] else
    let ranks := info.ranks
    (pcs.map fun pc => (ranks[pc]!,pc)).qsort (fun a b => a.1 < b.1)

private def Sites.start (sites : Sites) (rank : Nat) :=
  Analysis.partitionPoint sites (·.1 < rank)

private def Sites.overlaps (sites : Sites) (r : Region) :=
  (sites[sites.start r.first]?).any (·.1 < r.stop)

private def Sites.within (sites : Sites) (r : Region) : Array Nat :=
  if sites.isEmpty then #[] else
    let slice := sites.extract (sites.start r.first) (sites.start r.stop)
    (slice.map Prod.snd).qsort (· < ·)

/-- Ordinary and translated spans keep the source order of their access sites. -/
def spanAt? (spans : Array Span) (pc : Nat) : Option Span :=
  let i := Analysis.partitionPoint spans (·.pc < pc)
  (spans[i]?).filter (·.pc == pc)

theorem spanAt?_of_sorted {spans : Array Span} {i : Nat} (h : i < spans.size)
    (sorted : ∀ j (ok : j < spans.size), spans[j].pc < spans[i].pc ↔ j < i) :
    spanAt? spans spans[i].pc = some spans[i] := by
  unfold spanAt?
  rw [Analysis.partitionPoint_eq (Nat.le_of_lt h) (by simpa using sorted)]
  simp [h]

/-- Share effects, resolved comparisons and access sites across loop regions. -/
structure Definitions (p : CheckedProc) where
  effects : Nat → RegionEffects := fun _ => {}
  decisions : Std.HashMap Nat Bool := {}
  slotTable : Thunk (SlotTable p) := Thunk.mk fun _ => p.slotTable
  accessSites : Array (Nat × Nat) := #[]
  private resolved : Sites := #[]
  private retains : String → Nat → Bool := fun _ _ => false

instance : Inhabited (Definitions p) := ⟨{}⟩

@[inline] def Definitions.slots (d : Definitions p) := d.slotTable.get.val

/-- The source index has no resolved comparisons or assumptions about inputs. -/
def Definitions.build (p : CheckedProc) (effects : EffectPlan) (info : Info p := discover p) :
    Definitions p := Id.run do
  let slots := p.slotTable
  let mut accessPCs := #[]
  for h : pc in [:p.code.size] do
    if Optimizer.Access.streamCandidate slots.val p.code[pc] then accessPCs := accessPCs.push pc
  let table := RegionEffects.analyze effects slots info
  let owners := info.directOwners
  return {
    retains := effects.retains
    slotTable := Thunk.pure slots, accessSites := Sites.build info accessPCs
    effects := fun head => table.get[owners[head]!]! }

/-- Apply known comparisons for selection. The unmodified source index
    remains available for independent replay of proposed schedules. -/
def Definitions.resolve (source : Definitions p) (info : Info p)
    (decisions : Std.HashMap Nat Bool) (stored : StoredWord.Plan p := none) : Definitions p := Id.run do
  let mut decisions := decisions
  if stored.isSome then
    for h : pc in [:p.code.size] do
      let .step (.cmp c a b) .. := p.code[pc] | continue
      if !decisions.contains pc then
        if let some ok := stored.comparison? pc c a b then decisions := decisions.insert pc ok
  let resolved := if decisions.isEmpty then #[] else Sites.build info decisions.keysArray
  return {source with decisions,resolved}

def Definitions.hasDecision (d : Definitions p) (r : Region) :=
  !d.resolved.isEmpty && d.resolved.overlaps r

/-- A reached instruction owns its retained outcomes, including those
    leaving the region. Absence means the instruction was unreachable. -/
private abbrev Paths := Std.HashMap Nat (List (Nat × SSA.Exit))

private structure Projection (p : CheckedProc) where
  region : Region
  defs : Definitions p
  constants : Std.HashMap SSA.Value UInt64
  paths : Option Paths := none
  /-- At an external entry, express bases in terms of the trip limit. -/
  entryLimit : Option SSA.Value := none

private def Projection.admits (q : Projection p) (edge : SSA.Edge) (target : Nat) := match edge with
  | .entry => true
  | .from source exit => match q.paths with
    | none => q.entryLimit.isNone || !q.region.contains source
    | some paths => !q.region.contains source || (paths.getD source []).contains (target,exit)

private abbrev Cache := Std.HashMap SSA.Value (Option Linear)

private inductive Query where
  | absent
  | answer (value : Linear)
  | input (v : SSA.Value) (resume : Linear → Query)

@[inline] private def Query.of (result : Option Linear) := result.elim Query.absent Query.answer

private def Projection.join (q : Projection p) (pc : Nat) (common : Option Linear) : List (SSA.Edge × SSA.Value) → Query
  | [] => .of common
  | (edge,input)::rest =>
    if !q.admits edge pc then Projection.join q pc common rest
    else .input input fun x =>
      if common.any (· != x) then .absent else Projection.join q pc (some x) rest

@[inline] private def Projection.query {p : CheckedProc} (q : Projection p) (v : SSA.Value) : StateM Cache Query := do
  unless q.constants.isEmpty do
    if let some n := q.constants[v]? then return .answer ⟨none,0,n⟩
  if let .literal n := v then return .answer ⟨none,0,n⟩
  if v matches .vacant | .boolean _ then return .absent
  if let some limit := q.entryLimit then
    if v == limit then return .answer ⟨some v,1,0⟩
    -- Reaching through an enclosing join could substitute a previous
    -- dynamic instance of the limit.
    if v matches .param .. then return .absent
    unless invariant q.region v do return .absent
  else
    if let .param pc _ := v then
      if pc == q.region.header then return .answer ⟨some v,1,0⟩
    if invariant q.region v then return .answer ⟨some v,1,0⟩
  let prior ← modifyGet fun (cache : Cache) => cache.getThenInsertIfNew? v none
  if let some previous := prior then return .of previous
  match v with
  | .param pc _ =>
    let some param := p.graph.parameter? v | return .absent
    return Projection.join q pc none param.incoming
  | .result pc home ok =>
    let some site := p.graph.sites[pc]? | return .absent
    match site.instruction with
    | .step (.call name _ args _) .. =>
      -- A retained word may have a new name on either reply.
      let some i := args.findIdx? (fun b => b.output? ok == some v) | return .absent
      unless q.defs.retains name i do return .absent
      let some input := args[i]!.input? | return .absent
      return .input input fun x => .answer x
    | .step (.bin op d left right) .. =>
      unless ok && d.home == home do return .absent
      let some a := left.value? | return .absent
      if let .literal n := right then
        let b := if q.constants.isEmpty then n else q.constants.getD (.literal n) n
        return .input a fun x => .of (inline Linear.binary op x ⟨none,0,b⟩)
      let some b := right.value? | return .absent
      return .input a fun x => .input b fun y => .of (x.binary op y)
    | _ => return .absent
  | _ => return .absent

/-- Every suspended query has a provisional unknown in the cache.
    Only a successful answer to that query replaces its entry. -/
private partial def Projection.solve (q : Projection p) (demand : Query)
    (stack : List (SSA.Value × (Linear → Query)) := []) : StateM Cache (Option Linear) := do
  match demand with
  | .absent => return none
  | .answer x =>
    let (key,resume)::rest := stack | return some x
    modify (·.modify key fun _ => some x)
    Projection.solve q (resume x) rest
  | .input src resume =>
    match ← q.query src with
    | .absent => return none
    | .answer x => Projection.solve q (resume x) stack
    | child => Projection.solve q child ((src,resume)::stack)

private def Projection.linear (q : Projection p) (v : SSA.Value) : StateM Cache (Option Linear) := do
  match ← q.query v with
  | .absent => return none
  | .answer x => return some x
  | more => q.solve more [(v,Query.answer)]

/-- An entry guard may make an entire layout arm unreachable. Keep ordinary
    success and refusal distinct, including at a join with the same target. -/
private def Projection.reachable (q : Projection p) : StateM Cache Paths := do
  let mut paths : Paths := {}
  let mut pending := [q.region.header]
  while !pending.isEmpty do
    let pc :: rest := pending | break
    pending := rest
    if paths.contains pc then continue
    let mut next := SSA.successors p.code[pc]!
    if let some take := q.defs.decisions[pc]? then
      next := next.filter (·.2 == (if take then .success else .refusal))
    else if let .step (.cmp cmp left right) .. := p.graph.sites[pc]!.instruction then
      if let some a := left.value? then
        if let some b := right.value? then
          if let some ⟨none,_,x⟩ ← q.linear a then
            if let some ⟨none,_,y⟩ ← q.linear b then
              let taken := if cmp.eval x y then SSA.Exit.success else .refusal
              next := next.filter (·.2 == taken)
    paths := paths.insert pc next
    for (target,_) in next do
      if q.region.contains target then pending := target :: pending
  return paths

/-- Specialize monotone access endpoints to the loop's upper limit. A base
    defined on several external entries must have the same modular expression
    on each of them. Other inputs and cyclic dependencies remain unknown. -/
def Definitions.entryBases (defs : Definitions p) (r : Region) (limit : Arg)
    (spans : Array Span) : Array (Option Linear) := Id.run do
  let value := fun (a : Arg) => match a with
    | .lit n => some (SSA.Value.literal n)
    | .reg i => p.graph.valueAt? r.header i
  let some stop := value limit | return #[]
  unless invariant r stop do return #[]
  let q : Projection p := {region := r, defs, constants := {}, entryLimit := some stop}
  let atEntry : Span → StateM Cache (Option Linear) := fun s => do
    let some v := value s.base | return none
    if let .param pc _ := v then
      if pc == r.header then
        let some param := p.graph.parameter? v | return none
        return ← Projection.solve q (q.join pc none param.incoming)
    q.linear v
  return (spans.mapM atEntry).run' {}

/-- Read an SSA definition in its actual live home at the region entry. -/
def headerArg? (p : CheckedProc) (r : Region) (v : SSA.Value) : Option Arg := do
  if let .literal n := v then return .lit n
  if let some i := v.home? then
    if p.graph.valueAt? r.header i == some v then return .reg i
  let row ← p.graph.values[r.header]?
  let (i,_) ← row.toList.find? (·.2 == v)
  return .reg i

/-- Literal comparisons on loop-invariant words suggest versions directly
    from checked source. A target can budget these candidates before asking
    for any specialized facts. -/
def entryGuards (p : CheckedProc) (r : Region) (budget := r.size) : Array (Nat × UInt64) := Id.run do
  let mut guards := #[]
  let candidate := fun (operand literal : SSA.Word) => do
    let v ← operand.value?
    guard (invariant r v)
    let .literal n ← literal.value? | none
    let .reg home ← headerArg? p r v | none
    return (home,n)
  for pc in r.members do
    let .step (.cmp .eq a b) .. := p.graph.sites[pc]!.instruction | continue
    if let some g := (candidate a b).orElse (fun _ => candidate b a) then
      if guards.size == budget then break
      unless guards.contains g do guards := guards.push g
  return guards

private def Projection.recurrence? (q : Projection p) (param : SSA.Parameter) :
    StateM Cache (Option Recurrence) := do
  let some home := param.value.home? | return none
  let mut initial := []
  let mut delta := none
  for (edge,input) in param.incoming do
    let internal := match edge with | .entry => false | .from pc _ => q.region.contains pc
    if internal then
      unless q.admits edge q.region.header do continue
      let some x ← q.linear input | return none
      unless x.atom == some param.value && x.scale == 1 do return none
      let step := Linear.signed x.offset
      if delta.any (· != step) then return none
      delta := some step
    else initial := (edge,input) :: initial
  if initial.isEmpty then return none
  return delta.map fun k => ⟨param.value,home,initial.reverse,k⟩

/-- An exact trip excludes early exits, operations that may terminate the
    worker, and cycles inside one lap. Removing edges into the header leaves
    only the steps before reaching another lap or the controlling exit. -/
def exactLaps (p : CheckedProc) (r : Region) (test : Nat) : Bool :=
  r.children.isEmpty &&
  r.exits.all (fun e => match e.edge with | .from pc _ => pc == test | .entry => false) &&
  r.members.all (fun pc => match p.code[pc]! with
    | .jump _ => true
    | .step op .. => (op matches .set .. | .bin .. | .cmp .. | .countZeros .. | .select .. | .move .. | .clear ..)
    | _ => false) &&
  match Analysis.Postorder.ofRoots r.members.toList (fun pc =>
      .ok ((Instr.successors p.code[pc]!).filter fun dst => dst != r.header && r.contains dst)) with
  | .ok (order,false) => order.length == r.size
  | _ => false

private def Projection.tripAt? (q : Projection p) (recurs : Array Recurrence) (pc : Nat)
    (post : Bool) : StateM Cache (Option Trip) := do
  let r := q.region
  let .step (.cmp cmp left right) yes no := p.graph.sites[pc]!.instruction | return none
  let enter := r.contains yes
  if enter == r.contains no then return none
  let body := if enter then yes else no
  let exit := if enter then no else yes
  if post != (body == r.header) then return none
  let choose (counter bound : SSA.Word) (rel : IR.WordRelation) : StateM Cache (Option Trip) := do
    let some c := counter.value? | return none
    let some v ← q.linear c | return none
    let some atom := v.atom | return none
    let some induction := recurs.find? (·.value == atom) | return none
    unless v.scale == 1 && induction.step != 0 do return none
    let some b := bound.value? | return none
    let some boundExpr ← q.linear b | return none
    let limit := match boundExpr.atom with
      | none => some (.lit boundExpr.offset)
      | some base =>
        if boundExpr.scale == 1 && boundExpr.offset == 0 &&
            (invariant r base || recurs.any (fun x => x.value == base && x.step == 0))
        then headerArg? p r base else none
    let some limit := limit | return none
    return some ⟨pc,induction.home,induction.step,Linear.signed v.offset,limit,rel,body,exit,post,
      if exactLaps p r pc then .exact else .upper⟩
  let rel := cmp.edge enter
  if let some t ← choose left right rel then return some t
  choose right left rel.flip

private def Projection.span? (q : Projection p) (recurs : Array Recurrence) (pc : Nat) :
    StateM Cache (Option Span) := do
  let some a := Optimizer.Access.streamAt p pc | return none
  let source := match a.index with
    | .lit n => some (SSA.Value.literal n)
    | .reg i => p.graph.valueAt? pc i
  let some source := source | return none
  let some x ← q.linear source | return none
  let location : Option (Arg × Int) := match x.atom with
    | none => some (.lit 0,0)
    | some v => do
      let base ← headerArg? p q.region v
      if let some rec := recurs.find? (·.value == v) then return (base,Linear.signed x.scale * rec.step)
      guard (invariant q.region v)
      return (base,0)
  let some (base,step) := location | return none
  let offset := if x.atom.isNone then Int.ofNat x.offset.toNat else Linear.signed x.offset
  return some ⟨pc,a.owner,a.width,base,Linear.signed x.scale,offset,step⟩

/-- Guarded specialization substitutes only values defined outside this loop
    and available in the nominated frame home at the header. -/
private def Projection.build {p : CheckedProc} (defs : Definitions p) (r : Region)
    (guards : List (Nat × UInt64)) : Projection p × List (Nat × UInt64) := Id.run do
  let mut constants := {}
  let mut required := []
  for (home,n) in guards do
    if let some v := p.graph.valueAt? r.header home then
      if invariant r v then
        constants := constants.insert v n
        required := (home,n) :: required
  let initial : Projection p := {region := r, defs, constants}
  let q := if constants.isEmpty && !defs.hasDecision r then initial else
    {initial with paths := some (initial.reachable.run' {})}
  return (q,required.reverse)

/-- Recover the modular expression of each demanded SSA word in one walk.
    A shared subtree or control-flow join is evaluated once per batch. -/
@[inline] def Definitions.foldForms {p : CheckedProc} (defs : Definitions p) (r : Region)
    (facts : Facts p) (values : Array SSA.Value) (init : α) (use : α → SSA.Value → Linear → α) : α :=
  let (q,_) := Projection.build defs r facts.guards
  let step := fun acc v => do return (← q.linear v).elim acc (use acc v)
  (values.foldlM step init).run' {}

def Definitions.facts {p : CheckedProc} (defs : Definitions p) (r : Region)
    (guards : List (Nat × UInt64) := []) : Facts p := Id.run do
  let (q,required) := Projection.build defs r guards
  let action : StateM Cache (Facts p) := do
    let mut recurs := #[]
    for param in (p.graph.parametersAt r.header).reverse do
      if let some rec ← q.recurrence? param then recurs := recurs.push rec
    let mut trip := none
    for pc in [r.header:p.code.size] do
      if p.graph.heads[pc]! != r.header then break
      if let some t ← q.tripAt? recurs pc false then
        trip := some t
        break
    if trip.isNone && r.latches.size == 1 then trip ← q.tripAt? recurs r.latches[0]! true
    let mut spans := #[]
    let sites := Sites.within defs.accessSites r
    for pc in sites do
      if q.paths.any (!·.contains pc) then continue
      -- A pre-test block executes once more on the final failed comparison.
      if trip.any (fun t => !t.postTest && p.graph.heads[pc]! == r.header && pc < t.test) then continue
      if let some span ← q.span? recurs pc then spans := spans.push span
    return ⟨Thunk.mk (fun _ => defs.effects r.header),recurs,trip,sites,spans,required⟩
  return action.run' {}

end Vive.Core.Loops
