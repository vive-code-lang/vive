-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Effects
import Vive.Core.Optimize.Loops.Iteration
import Vive.Core.Optimize.Loops.Linear
import Vive.Core.Optimize.IndexedAccess
import Vive.Core.StoredWordPlan

namespace Vive.Core.Loops

/-- Index joins once for all the regions of a checked procedure. -/
structure Definitions (p : CheckedProc) where
  effects : Nat → RegionEffects := fun _ => {}
  decisions : Std.HashMap Nat Bool := {}
  slots : Array Slot := #[]
  accessSites : Array (Nat × Nat) := #[]
  joins : Std.HashMap SSA.Value SSA.Parameter := {}
  headers : Std.HashMap Nat (Array SSA.Parameter) := {}
  deriving Inhabited

def Definitions.build (p : CheckedProc) (decisions : Std.HashMap Nat Bool := {})
    (info : Info p := discover p) (effects : EffectPlan := EffectPlan.build {records := [],procs := [p]} {})
    (stored : StoredWord.Plan p := none) : Definitions p := Id.run do
  let mut decisions := decisions
  let slots := p.decl.slots.toArray
  let mut accessPCs := #[]
  for h : pc in [:p.code.size] do
    if Optimizer.Access.streamCandidate slots p.code[pc] then accessPCs := accessPCs.push pc
    -- A comparison already resolved on the ordinary path needs no versioned loop.
    if let .step (.cmp c a b) .. := p.code[pc] then
      if stored.isSome && !decisions.contains pc then
        if let some ok := stored.comparison? pc c a b then decisions := decisions.insert pc ok
  let mut sites := #[]
  unless accessPCs.isEmpty do
    let ranks := info.ranks
    sites := (accessPCs.map fun pc => (ranks[pc]!,pc)).qsort (fun a b => a.1 < b.1)
  let table := RegionEffects.analyze effects p info
  let owners := info.directOwners
  let mut d : Definitions p :=
    {decisions, slots, accessSites := sites, effects := fun head => table.get[owners[head]!]!}
  for param in p.graph.parameters do
    let .param pc _ := param.value | continue
    d := {d with joins := d.joins.insert param.value param
                 headers := d.headers.alter pc fun old => some ((old.getD #[]).push param)}
  return d

private def Definitions.accesses (d : Definitions p) (r : Region) : Array Nat := Id.run do
  if d.accessSites.isEmpty then return #[]
  let lower := fun (key : Nat) => Id.run do
    let mut lo := 0
    let mut hi := d.accessSites.size
    while lo < hi do
      let mid := (lo+hi)/2
      if d.accessSites[mid]!.1 < key then lo := mid+1 else hi := mid
    return lo
  return ((d.accessSites.extract (lower r.first) (lower r.stop)).map Prod.snd).qsort (· < ·)

/-- Values with one definition outside the given natural loop. -/
def invariant (r : Region) : SSA.Value → Bool
  | .input _ | .literal _ | .boolean _ => true
  | .result pc .. | .param pc _ => !r.contains pc
  | .vacant => false

private structure Paths where
  members : Std.HashSet Nat := {}
  edges : Std.HashSet (SSA.Edge × Nat) := {}
  deriving Inhabited

private structure Projection (p : CheckedProc) where
  region : Region
  defs : Definitions p
  constants : Std.HashMap SSA.Value UInt64
  paths : Option Paths := none
  /-- At an external entry, express bases in terms of the trip limit. -/
  entryLimit : Option SSA.Value := none

private def Projection.admits (q : Projection p) (edge : SSA.Edge) (target : Nat) := match edge with
  | .entry => true
  | .from source _ => !q.region.contains source || q.paths.elim true (fun paths => paths.edges.contains (edge,target))

private abbrev Cache := Std.HashMap SSA.Value (Option Linear)

/-- Follow only the demanded SSA definitions. A nested cyclic dependency stays
    unknown. All access and induction queries in this region share the cache. -/
private partial def Projection.linear {p : CheckedProc} (q : Projection p) (v : SSA.Value) :
    StateM Cache (Option Linear) := do
  if let some n := q.constants[v]? then return some ⟨none,0,n⟩
  if let .literal n := v then return some ⟨none,0,n⟩
  if v == .vacant || (v matches .boolean _) then return none
  if let some limit := q.entryLimit then
    if v == limit then return some ⟨some v,1,0⟩
    -- Reaching through an enclosing join could substitute a previous
    -- dynamic instance of the limit.
    if v matches .param .. then return none
    unless invariant q.region v do return none
  else
    if invariant q.region v then return some ⟨some v,1,0⟩
    if let .param pc _ := v then
      if pc == q.region.header then return some ⟨some v,1,0⟩
  if let some previous := (← get)[v]? then return previous
  modify (·.insert v none)
  let answer ← match v with
    | .param pc _ => do
      let some param := q.defs.joins[v]? | pure none
      let mut common := none
      for (edge,input) in param.incoming do
        unless q.admits edge pc do continue
        let some x ← Projection.linear q input | return none
        if common.any (· != x) then return none
        common := some x
      pure common
    | .result pc home true => do
      let some site := p.graph.sites[pc]? | pure none
      let .step (.bin op d left right) .. := site.instruction | pure none
      unless d.home == home do return none
      let some a := left.value? | pure none
      let some b := right.value? | pure none
      let some x ← Projection.linear q a | pure none
      let some y ← Projection.linear q b | pure none
      pure (x.binary op y)
    | _ => pure none
  modify (·.insert v answer)
  return answer

/-- An entry guard may make an entire layout arm unreachable. Keep ordinary
    success and refusal distinct, including at a join with the same target. -/
private def Projection.reachable (q : Projection p) : StateM Cache Paths := do
  let mut paths : Paths := {}
  let mut pending := [q.region.header]
  while !pending.isEmpty do
    let pc :: rest := pending | break
    pending := rest
    if paths.members.contains pc then continue
    paths := { paths with members := paths.members.insert pc }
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
    for (target,exit) in next do
      paths := { paths with edges := paths.edges.insert (.from pc exit,target) }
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
        let some param := defs.joins[v]? | return none
        let mut common := none
        for (edge, input) in param.incoming do
          if let .from pred _ := edge then if r.contains pred then continue
          let some x ← q.linear input | return none
          if common.any (· != x) then return none
          common := some x
        return common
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
def entryGuards (p : CheckedProc) (r : Region) : Array (Nat × UInt64) := Id.run do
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
      unless guards.contains g do guards := guards.push g
  return guards

structure Recurrence where
  value : SSA.Value
  home : Nat
  initial : List (SSA.Edge × SSA.Value)
  step : Int
  deriving Repr, Inhabited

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

/-- Every admitted body path reaches a backedge or the controlling exit. Keep
    an upper bound when an opaque operation may terminate, or a nested cycle
    can keep one lap running indefinitely. -/
private def exactLaps (p : CheckedProc) (r : Region) (test : Nat) : Bool := Id.run do
  unless r.exits.all (fun e => match e.edge with | .from pc _ => pc == test | .entry => false) do
    return false
  unless r.children.isEmpty do return false
  let mut degrees : Std.HashMap Nat Nat := {}
  let mut edges : Std.HashMap Nat (List Nat) := {}
  for pc in r.members do
    let ins := p.code[pc]!
    match ins with
    | .jump _ => pure ()
    | .step op .. =>
      unless op matches .set .. | .bin .. | .cmp .. | .countZeros .. | .select .. | .move .. | .clear .. do
        return false
    | _ => return false
    let next := (Instr.successors ins).filter fun dst => dst != r.header && r.contains dst
    edges := edges.insert pc next
    for dst in next do degrees := degrees.insert dst (degrees.getD dst 0 + 1)
  let mut todo := r.members.toList.filter fun pc => degrees.getD pc 0 == 0
  let mut visited := 0
  while !todo.isEmpty do
    let pc :: rest := todo | break
    todo := rest
    visited := visited + 1
    for dst in edges.getD pc [] do
      let n := degrees.getD dst 0 - 1
      degrees := degrees.insert dst n
      if n == 0 then todo := dst :: todo
  return visited == r.size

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

structure Facts (p : CheckedProc) where
  effects : Thunk RegionEffects := Thunk.mk fun _ => {}
  recurrences : Array Recurrence := #[]
  trip : Option Trip := none
  sites : Array Nat := #[]
  accesses : Array Span := #[]
  guards : List (Nat × UInt64) := []

instance : Inhabited (Facts p) := ⟨{}⟩

abbrev StepCache := Std.HashMap (Nat × SSA.Value) (Option Linear)

/-- Project only the rate relative to the counted column. Every nonliteral
    origin stays symbolic, even at rate zero, so a varying column times an
    unknown pitch cannot masquerade as a known stride. -/
private partial def column? (p : CheckedProc) (r : Region) (counter v : SSA.Value) :
    StateM StepCache (Option Linear) := do
  let moving := fun n => ({atom := some counter,scale := n,offset := 0} : Linear)
  if let .literal n := v then return some ⟨none,0,n⟩
  if invariant r v then return some (moving 0)
  if v == counter then return some (moving 1)
  let .result pc home true := v | return none
  let key := (r.header,v)
  if let some previous := (← get)[key]? then return previous
  modify (·.insert key none)
  let .step (.bin op dst left right) .. := p.graph.sites[pc]!.instruction | return none
  unless dst.home == home do return none
  let some a := left.value? | return none
  let some b := right.value? | return none
  let some x ← column? p r counter a | return none
  let some y ← column? p r counter b | return none
  let rate :=
    if x.atom.isNone && y.atom.isNone then x.binary op y
    else if x.scale == 0 && y.scale == 0 then some (moving 0)
    else (x.binary op y).map (fun z => moving z.scale)
  modify (·.insert key rate)
  return rate

/-- An independent row origin may prevent a one-base span. For load width
    decisions the change per lap still suffices. -/
def Facts.readStep? {p : CheckedProc} (f : Facts p) (r : Region) (pc : Nat) :
    StateM StepCache (Option Int) := do
  if let some span := f.accesses.binSearch {(default : Span) with pc} (fun x y => x.pc < y.pc) then
    return some span.step
  let some trip := f.trip | return none
  let .step op .. := p.graph.sites[pc]!.instruction | return none
  let index := match op with
    | .byteLoad _ _ i _ | .octetLoad _ _ i _ => i.value?
    | _ => none
  let some index := index | return none
  let rate ← column? p r (.param r.header trip.counter) index
  return rate.map fun x => Linear.signed x.scale * trip.step

def Span.writes (s : Span) (p : CheckedProc) : Bool :=
  p.code[s.pc]! matches .step (.store ..) .. | .step (.byteStore ..) ..

/-- Match each access in the region to its inferred span. Both lists are in
    instruction order. Some sites lack a span until a variant is selected. -/
@[inline] def Facts.foldAccesses {p : CheckedProc} (f : Facts p) (init : α)
    (visit : α → Nat → Optimizer.Access → Bool → α) : α := Id.run do
  let mut cursor := 0
  let mut out := init
  for pc in f.sites do
    let some access := Optimizer.Access.streamAt p pc | continue
    let known := f.accesses[cursor]?.any (·.pc == pc)
    if known then cursor := cursor + 1
    out := visit out pc access known
  return out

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
  let q := if constants.isEmpty && (defs.decisions.isEmpty || !defs.decisions.toList.any (fun e => r.contains e.1)) then initial else
    {initial with paths := some (initial.reachable.run' {})}
  return (q,required.reverse)

/-- Recover the modular expression of each demanded SSA word in one walk.
    A shared subtree or control-flow join is evaluated once per batch. -/
def Definitions.scalarForms {p : CheckedProc} (defs : Definitions p) (r : Region)
    (facts : Facts p) (values : Array SSA.Value) : Std.HashMap SSA.Value Linear := Id.run do
  let (q,_) := Projection.build defs r facts.guards
  let action : StateM Cache (Std.HashMap SSA.Value Linear) := do
    let mut found := {}
    for v in values do
      if let some expression ← q.linear v then found := found.insert v expression
    return found
  return action.run' {}

def Definitions.facts {p : CheckedProc} (defs : Definitions p) (r : Region)
    (guards : List (Nat × UInt64) := []) : Facts p := Id.run do
  let (q,required) := Projection.build defs r guards
  let action : StateM Cache (Facts p) := do
    let mut recurs := #[]
    for param in defs.headers.getD r.header #[] do
      if let some rec ← q.recurrence? param then recurs := recurs.push rec
    let mut trip := none
    for pc in [r.header:p.code.size] do
      if p.graph.heads[pc]! != r.header then break
      if let some t ← q.tripAt? recurs pc false then
        trip := some t
        break
    if trip.isNone && r.latches.size == 1 then trip ← q.tripAt? recurs r.latches[0]! true
    let mut spans := #[]
    let sites := defs.accesses r
    for pc in sites do
      if q.paths.any (!·.members.contains pc) then continue
      -- A pre-test block executes once more on the final failed comparison.
      if trip.any (fun t => !t.postTest && p.graph.heads[pc]! == r.header && pc < t.test) then continue
      if let some span ← q.span? recurs pc then spans := spans.push span
    return ⟨Thunk.mk (fun _ => defs.effects r.header),recurs,trip,sites,spans,required⟩
  return action.run' {}

def facts (p : CheckedProc) (r : Region) : Facts p := (Definitions.build p).facts r

end Vive.Core.Loops
