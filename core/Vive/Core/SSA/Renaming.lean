-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Lemmas
import Vive.Core.IR.Occupancy
import Vive.Core.SSA.Saved

namespace Vive.Core.SSA.Builder

private theorem Named.uniform (order : cfg.predecessors[pc]! = e :: es)
    (first : Incoming cfg e i v) (rest : ∀ k ∈ es, Incoming cfg k i v) : Named cfg pc i v := by
  by_cases self : v = .param pc i
  · rw [self]; exact .parameter
  let rows := (e :: es).reverse.map (fun k => (k,v))
  refine .common rows (by simp [rows,order,Function.comp_def]) ?_ ?_
  · intro k _ h
    obtain ⟨j,mem,eq⟩ := List.mem_map.mp h
    cases eq
    rcases List.mem_cons.mp (List.mem_reverse.mp mem) with rfl | tail
    · exact first
    · exact rest _ tail
  · cases h : (e :: es).reverse with
    | nil => simp at h
    | cons k ks =>
      simp only [rows,h,List.map_cons]
      simp [Value.commonBy?,self,List.all_eq_true]

private def Follows (cfg : CFG) (pc prev : Nat) :=
  (∃ via, cfg.predecessors[pc]! = [.from prev via]) ∨
    (∃ x y, cfg.predecessors[pc]! = [.from prev x,.from prev y])

/-- When all incoming edges leave one instruction and the slot survives
    both exits, the continuation inherits its name. -/
private theorem Named.forward {cfg : CFG} (order : Follows cfg pc prev)
    (yes : cfg.effects[prev]!.success.lookup i = none)
    (no : cfg.effects[prev]!.refusal.lookup i = none)
    (source : Named cfg prev i v) : Named cfg pc i v := by
  have reached (e : Exit) : Incoming cfg (.from prev e) i v := by
    refine .kept ?_ source
    cases e <;> first | exact yes | exact no | rfl
  rcases order with ⟨via,one⟩ | ⟨x,y,order⟩
  · exact .sole one (reached via)
  exact Named.uniform order (reached x) (by simpa using reached y)

private abbrev Writes := Std.HashMap Nat Nat

/-- Track an unchanged slot by a mask for cleanups or by its last write
    for forward reads. Updating one slot preserves all other origins. -/
private structure Changes (α β : Type) where
  kept : α → Nat → β → Prop
  write : (seen : α) → (k : Nat) → {out : α // ∀ i tag, kept out i tag → kept seen i tag ∧ i ≠ k}

@[inline] private def masked : Changes Occupancy Unit where
  kept s i _ := s.contains i = false
  write s k := ⟨s.set k true,fun i _ h => by
    have ne : k ≠ i := by rintro rfl; simp at h
    exact ⟨by simpa [ne] using h,ne.symm⟩⟩

@[inline] private def indexed (pc : Nat) : Changes Writes (Option Nat) where
  kept s i tag := s[i]? = tag ∧ tag ≠ some pc
  write s k := ⟨s.insert k pc,fun i tag h => by
    have ne : k ≠ i := by rintro rfl; simp at h; exact h.2 h.1.symm
    exact ⟨by simpa [Std.HashMap.getElem?_insert,ne] using h,ne.symm⟩⟩

@[inline] private def Changes.add (rule : Changes α β) (seen : α) (ws : List (Nat × Definition)) :
    {out : α // ∀ i tag, rule.kept out i tag → rule.kept seen i tag ∧ ws.lookup i = none} :=
  ⟨ws.foldl (fun s w => (rule.write s w.1).val) seen,by
    intro i tag miss
    induction ws generalizing seen with
    | nil => exact ⟨miss,rfl⟩
    | cons w tail ih =>
      obtain ⟨k,_⟩ := w
      obtain ⟨h,rest⟩ := ih (rule.write seen k).val miss
      obtain ⟨h,ne⟩ := (rule.write seen k).property i tag h
      have diff : (i == k) = false := by simp [ne]
      exact ⟨h,by simp [List.lookup,diff,rest]⟩⟩

private structure Chain (cfg : CFG) (pc : Nat) where
  start : Nat
  writes : Writes
  back : ∀ i v, Named cfg (writes[i]?.getD start) i v → Named cfg pc i v

private def beginChain (cfg : CFG) (pc : Nat) : Chain cfg pc :=
  ⟨pc,{},by simp⟩

private def Chain.extend (prior : Chain cfg prev) (pc : Nat)
    (order : Follows cfg pc prev) : Chain cfg pc :=
  let rule := indexed pc
  let yes := rule.add prior.writes cfg.effects[prev]!.success
  let no := rule.add yes.val cfg.effects[prev]!.refusal
  ⟨prior.start,no.val,by
    intro i v src
    by_cases hit : no.val[i]? = some pc
    · simpa only [hit,Option.getD_some] using src
    obtain ⟨h,onNo⟩ := no.property i _ ⟨rfl,hit⟩
    obtain ⟨same,onYes⟩ := yes.property i _ h
    rw [← same.1] at src
    exact Named.forward order onYes onNo (prior.back i v src)⟩

private abbrev Chains (cfg : CFG) := Std.DHashMap Nat (Chain cfg)

@[inline] private def parent? (cfg : CFG) (pc : Nat) : Option {prev // Follows cfg pc prev} :=
  match h : cfg.predecessors[pc]! with
  | [.from a x] =>
    if a < pc then some ⟨a,.inl ⟨x,h⟩⟩ else none
  | [.from a x,.from b y] =>
    if same : a = b ∧ a < pc then some ⟨a,.inr ⟨x,y,by simpa only [same.1] using h⟩⟩ else none
  | _ => none

/-- The edge order is shared by all parameters of this block. -/
private abbrev EdgeOrder (cfg : CFG) (pc : Nat) :=
  {plan : List Edge × Nat // plan = (cfg.predecessors[pc]!.reverse,cfg.predecessors[pc]!.length)}

/-- Many refusals can release the same earlier loans. Remember one name
    per slot at the last refusal that preserved it. Keep these extra
    bindings out of the graph and leave provisional parameters to joins. -/
private structure Recent (cfg : CFG) where
  slot : Nat
  pc : Nat
  value : Name cfg pc slot

private theorem kept (h : cfg.effects[pc]!.definition exit i = none)
    (u : Incoming cfg (.from pc exit) i v) : Named cfg pc i v := by
  cases u with
  | write hit | copied hit _ => rw [h] at hit; contradiction
  | kept _ n => exact n

private def Recent.refused? {cfg : CFG} (slot : Nat) : (e : Edge) → InputName cfg e slot → Option (Recent cfg)
  | .from k .refusal, value =>
    if value.val matches .param .. then none
    else if none_ : (cfg.effects[k]!.definition .refusal slot).isNone then
      some ⟨slot,k,value.val,kept (Option.isNone_iff_eq_none.mp none_) value.property⟩
    else none
  | _, _ => none

/-- Shared failure cleanups receive earlier live operands through many
    paths. A single origin suffices for every slot these paths preserve. -/
private structure Path (cfg : CFG) (reaches : Nat → Value → Prop) where
  start : Nat
  writes : Occupancy
  kept : ∀ i, writes.contains i = false → ∀ v, Named cfg start i v → reaches i v

private abbrev Cleanup (cfg : CFG) (pc : Nat) := Path cfg (Named cfg pc)
private abbrev Cleanups (cfg : CFG) := Std.DHashMap Nat (Cleanup cfg)

private def successRank : Edge → Nat
  | .from pc .success => pc+1
  | _ => 0

/-- Follow jumps in the failure tail back to a refusal or a
    previously summarized cleanup. -/
private def Cleanup.incoming? (cfg : CFG) (seen : Cleanups cfg) (root : Nat) :
    (e : Edge) → Option (Path cfg (Incoming cfg e))
  | .from src .refusal =>
    let mask : Occupancy := if cfg.entry.size ≤ 64 then .narrow 0 else .wide {}
    let writes := masked.add mask cfg.effects[src]!.refusal
    some ⟨src,writes.val,fun i h _ v => .kept (writes.property i () h).2 v⟩
  | .from pc .success => do
    guard (root < pc)
    let c : Cleanup cfg pc ← seen.get? pc <|> do
      match order : cfg.predecessors[pc]! with
      | [prev] =>
        if _h : successRank prev < pc+1 then
          let p ← Cleanup.incoming? cfg seen root prev
          return ⟨p.start,p.writes,fun i h _ v => .sole order (p.kept i h _ v)⟩
        else none
      | _ => none
    let writes := masked.add c.writes cfg.effects[pc]!.success
    return ⟨c.start,writes.val,fun i h _ v =>
      .kept (writes.property i () h).2 (c.kept i (writes.property i () h).1 _ v)⟩
  | _ => none
termination_by e => successRank e

private def within (start stop : Nat) : Edge → Bool
  | .from k _ => start ≤ k && k < stop
  | .entry => false

private theorem Named.backedge (order : cfg.predecessors[pc]! = [back,first])
    (initial : Incoming cfg first i v) (loop : Incoming cfg back i (.param pc i)) : Named cfg pc i v := by
  by_cases self : v = .param pc i
  · rw [self]; exact .parameter
  refine .common [(first,v),(back,.param pc i)] (by simp [order]) ?_ ?_
  · intro edge name mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact initial
    · exact loop
  · simp [Value.commonBy?,self]

private abbrev Carries (cfg : CFG) (start stop i : Nat) (v : Value) :=
  (∀ j, start ≤ j → j ≤ stop → Named cfg j i v) ∧
  (∀ e, within start stop e → Incoming cfg e i v)

private abbrev Prefix (cfg : CFG) (start pc i : Nat) (v : Value) :=
  (∀ j, start ≤ j → j < pc → Named cfg j i v) ∧
  (∀ e, within start pc e → Incoming cfg e i v)

private theorem Carries.atSite (src : Named cfg pc i v) : Carries cfg pc pc i v := by
  constructor
  · intro j lo hi
    have same : j = pc := by omega
    exact same.symm ▸ src
  · rintro (_|⟨k,out⟩) ok <;> simp [within] at ok <;> omega

private theorem Prefix.through (prior : Prefix cfg start pc i v)
    (next : Carries cfg pc stop i v) (hi : last ≤ stop) : Carries cfg start last i v := by
  constructor
  · intro j lower upper
    by_cases front : j < pc
    · exact prior.1 j lower front
    · exact next.1 j (by omega) (by omega)
  · rintro (_|⟨j,out⟩) inside
    · contradiction
    by_cases front : j < pc
    · apply prior.2; simp [within] at inside ⊢; omega
    · apply next.2; simp [within] at inside ⊢; omega

private structure Region (rule : Changes α β) (cfg : CFG) (start stop : Nat) (seen : Nat → β → Prop) where
  writes : α
  ordered : start ≤ stop
  kept : ∀ i tag, rule.kept writes i tag → seen i tag ∧
    ∀ v, Named cfg start i v → Carries cfg start stop i v

private def beginRegion (rule : Changes α β) (cfg : CFG) (start : Nat) (ws : α) : Region rule cfg start start (rule.kept ws) :=
  ⟨ws,Nat.le_refl _,fun _ _ h => ⟨h,fun _ src => Carries.atSite src⟩⟩

/-- Include both exits of the last site before stepping into its successor. -/
private def Region.leave {rule : Changes α β} (r : Region rule cfg start k initial) :
    {ws : α // ∀ i tag, rule.kept ws i tag → initial i tag ∧
      ∀ v, Named cfg start i v → Prefix cfg start (k+1) i v} :=
  let yes := rule.add r.writes cfg.effects[k]!.success
  let no := rule.add yes.val cfg.effects[k]!.refusal
  ⟨no.val,fun i tag h => by
    obtain ⟨h,onNo⟩ := no.property i tag h
    obtain ⟨h,onYes⟩ := yes.property i tag h
    obtain ⟨miss,walk⟩ := r.kept i tag h
    refine ⟨miss,fun v src => ?_⟩
    obtain ⟨names,edges⟩ := walk v src
    refine ⟨fun j lo hi => names j lo (by omega),?_⟩
    rintro (_|⟨j,out⟩) inside
    · contradiction
    by_cases last : j = k
    · subst j
      refine .kept ?_ (names k r.ordered (by omega))
      cases out <;> first | exact onYes | exact onNo | rfl
    · apply edges; simp [within] at inside ⊢; omega⟩

/-- Traversing the body with the header parameter proves the backedge.
    Traversing it with the entering name then covers every interior refusal. -/
private def Region.loop {rule : Changes α β} (r : Region rule cfg pc back seen)
    (order : cfg.predecessors[pc]! = [.from back .success,first]) :
    {ws : α // ∀ i tag, rule.kept ws i tag → seen i tag ∧
      ∀ v, Incoming cfg first i v → Carries cfg pc back i v} :=
  let writes := rule.add r.writes cfg.effects[back]!.success
  ⟨writes.val,fun i tag h => by
    obtain ⟨h,onBack⟩ := writes.property i tag h
    obtain ⟨miss,body⟩ := r.kept i tag h
    refine ⟨miss,fun v src => ?_⟩
    have param := (body _ .parameter).1 back r.ordered (by omega)
    exact body v (Named.backedge order src (.kept onBack param))⟩

/-- Extend through forward branches and loops with one entering
    predecessor and one backedge. Other edges need ordinary joins. -/
private def coverRegion? (whole : Bool) (rule : Changes α β) (cfg : CFG) (start stop k : Nat) {initial : Nat → β → Prop}
    (prior : Region rule cfg start k initial) : Option (Region rule cfg start stop initial) := do
  have lo := prior.ordered
  if done : k = stop then return done ▸ prior
  let pc := k+1
  if more : pc ≤ stop ∧ pc < cfg.predecessors.size then
    have bounds := more.2
    let before := prior.leave
    match hit : cfg.predecessors[pc] with
    | a :: tail =>
      have via := (getElem!_pos cfg.predecessors pc bounds).trans hit
      if earlier : (a :: tail).all (within start pc) then
        let next : Region rule cfg start pc initial := ⟨before.val,by omega,fun i tag h => by
          obtain ⟨miss,walk⟩ := before.property i tag h
          refine ⟨miss,fun v src => ?_⟩
          have path := walk v src
          have ok := List.all_eq_true.mp earlier
          have name := Named.uniform via (path.2 _ (ok _ (by simp))) (fun _ mem =>
            path.2 _ (ok _ (List.mem_cons_of_mem _ mem)))
          exact path.through (Carries.atSite name) (by omega)⟩
        coverRegion? whole rule cfg start stop pc next
      else match step : a, rest : tail with
        | .from back .success,[first] =>
          if enter : within start pc first ∧ pc ≤ back then
            -- Partial loop coverage serves refusal cleanups. Forward reads
            -- inside the loop must still resolve its block parameters.
            guard (!whole || back ≤ stop)
            let body ← coverRegion? whole rule cfg pc back pc (beginRegion rule cfg pc before.val)
            have order : cfg.predecessors[pc]! = [Edge.from back .success,first] := by
              simpa only [step,rest] using via
            let loop := body.loop order
            let last := min stop back
            let next : Region rule cfg start last initial := ⟨loop.val,by omega,fun i tag h => by
              obtain ⟨h,fromEdge⟩ := loop.property i tag h
              obtain ⟨miss,walk⟩ := before.property i tag h
              refine ⟨miss,fun v src => ?_⟩
              have path := walk v src
              exact path.through (fromEdge v (path.2 first enter.1)) (by omega)⟩
            coverRegion? whole rule cfg start stop last next
          else none
        | _,_ => none
    | [] => none
  else none
termination_by cfg.predecessors.size - k
decreasing_by all_goals omega

/-- If the entering region and the later cleanup preserve a slot,
    every incoming edge gives it the same name. -/
private def Path.cover (p : Path cfg (Incoming cfg edge)) (start : Nat)
    (order : cfg.predecessors[pc]! = edge :: rest) (prior : rest.all (within start p.start)) :
    Option (Cleanup cfg pc) := do
  let path ← coverRegion? (whole:=false) masked cfg start p.start start (beginRegion masked cfg start p.writes)
  return ⟨start,path.writes,fun i miss v src => by
    obtain ⟨h,walk⟩ := path.kept i () miss
    obtain ⟨names,edges⟩ := walk v src
    exact Named.uniform order (p.kept i h _ (names _ path.ordered (by omega)))
      (fun e mem => edges e (List.all_eq_true.mp prior e mem))⟩

/-- Two refusals can enter the same cleanup on opposite sides of a
    branch. Find the first predecessor needed by either path. -/
private def Cleanup.first (cfg : CFG) (start stop : Nat) : Nat :=
  if _h : start < stop then
    let first := cfg.predecessors[stop]!.foldl (fun n e =>
      match e with | .from pc _ => min n pc | .entry => n) start
    Cleanup.first cfg first (stop - 1)
  else start
termination_by stop

/-- An early success can drop every owner before a sibling refusal.
    Keep only the sites that actually lead to a shared cleanup. -/
private structure Arms (cfg : CFG) (root : Nat) (seen : Occupancy) where
  writes : Occupancy
  sites : Std.HashSet Nat
  earlier : ∀ i, writes.contains i = false → seen.contains i = false
  carries : ∀ i, writes.contains i = false → ∀ v, Named cfg root i v →
    ∀ k ∈ sites, Named cfg k i v ∧ ∀ x, Incoming cfg (.from k x) i v

private abbrev Arms.retains (a b : Arms cfg root seen) := ∀ k ∈ a.sites, k ∈ b.sites

private def Arms.add (a : Arms cfg root seen) (pc : Nat)
    (arrive : ∀ i, a.writes.contains i = false → ∀ v, Named cfg root i v → Named cfg pc i v) :
    {r : Arms cfg root seen // pc ∈ r.sites ∧ a.retains r} :=
  let out := (beginRegion masked cfg pc a.writes).leave
  let r : Arms cfg root seen := ⟨out.val,a.sites.insert pc,
    fun i h => a.earlier i (out.property i () h).1,fun i miss v src k h => by
      obtain ⟨miss,step⟩ := out.property i () miss
      simp only [Std.HashSet.mem_insert,beq_iff_eq] at h
      rcases h with rfl | old
      · have name := arrive i miss v src
        exact ⟨name,fun _ => (step v name).2 _ (by simp [within])⟩
      · exact a.carries i miss v src k old⟩
  ⟨r,by simp [r],fun k h => by simp [r,h]⟩

private def Arms.visit? (a : Arms cfg root seen) (pc : Nat) :
    Option {r : Arms cfg root seen // pc ∈ r.sites ∧ a.retains r} := do
  if hit : pc ∈ a.sites then return ⟨a,hit,fun _ h => h⟩
  if base : pc = root then return a.add pc (fun _ _ _ src => base.symm ▸ src)
  match fork : cfg.predecessors[pc]! with
  | [.from prev side] =>
    if _h : root ≤ prev ∧ prev < pc then
      let p ← Arms.visit? a prev
      let next := p.val.add pc fun i h v src =>
        .sole fork ((p.val.carries i h v src prev p.property.1).2 side)
      return ⟨next.val,next.property.1,fun k h => next.property.2 k (p.property.2 k h)⟩
    else none
  | _ => none
termination_by pc

private def Arms.enter? (a : Arms cfg root seen) (es : List Edge) :
    Option {r : Arms cfg root seen // a.retains r ∧ ∀ i, r.writes.contains i = false →
      ∀ v, Named cfg root i v → ∀ e ∈ es, Incoming cfg e i v} := do
  match es with
  | [] => return ⟨a,fun _ h => h,by simp⟩
  | .entry :: _ => none
  | .from pc via :: rest =>
    let one ← a.visit? pc
    let more ← Arms.enter? one.val rest
    return ⟨more.val,fun k h => more.property.1 k (one.property.2 k h),
      fun i h v src => List.forall_mem_cons.mpr
        ⟨(more.val.carries i h v src pc (more.property.1 _ one.property.1)).2 via,more.property.2 i h v src⟩⟩

private def Path.arms? (p : Path cfg (Incoming cfg edge)) (start : Nat)
    (order : cfg.predecessors[pc]! = edge :: rest) : Option (Cleanup cfg pc) := do
  let arms : Arms cfg start p.writes := ⟨p.writes,{},fun _ h => h,by simp⟩
  let head ← arms.visit? p.start
  let paths ← head.val.enter? rest
  return ⟨start,paths.val.writes,fun i miss v src => by
    have fromHead := paths.val.carries i miss v src p.start (paths.property.1 _ head.property.1)
    exact Named.uniform order (p.kept i (paths.val.earlier i miss) _ fromHead.1)
      (paths.property.2 i miss v src)⟩

/-- A contiguous path already includes every intervening write. -/
private def skips (cfg : CFG) (first pc : Nat) : Bool :=
  let head := cfg.heads[pc]!
  match cfg.predecessors[head]! with
  | [.from prev _] =>
    if _h : first ≤ prev ∧ prev < pc then prev+1 < head || skips cfg first prev else false
  | _ => false
termination_by pc

private def Cleanup.extend? (cfg : CFG) (seen : Cleanups cfg) (pc : Nat) : Option (Cleanup cfg pc) := do
  match order : cfg.predecessors[pc]! with
  | e :: rest =>
    let some (.from start .refusal) := rest.getLast? | none
    guard (start < pc)
    let p ← Cleanup.incoming? cfg seen pc e
    let cover := fun fromPC => do
      if fromPC+1 < p.start && skips cfg fromPC p.start then
        if let some path := p.arms? fromPC order then return path
      if prior : rest.all (within fromPC p.start) then p.cover fromPC order prior else none
    cover start <|> do
      let first := Cleanup.first cfg start p.start
      guard (first < start)
      cover first
  | _ => none

private def Cleanup.index (cfg : CFG) : Cleanups cfg := Id.run do
  let mut seen := {}
  for k in [:cfg.predecessors.size] do
    let pc := cfg.predecessors.size - 1 - k
    if let some summary := Cleanup.extend? cfg seen pc then
      seen := seen.insert pc summary
  return seen

private structure Renaming (s : Type) where
  cfg : CFG
  chains : ST.Ref s (Chains cfg)
  values : ST.Ref s (Stored cfg)
  parameters : ST.Ref s (Parameters cfg)
  recent : ST.Ref s (Array (Option (Recent cfg)))
  parameterReads : ST.Ref s (Array Nat)
  edges : ST.Ref s (Std.DHashMap Nat (EdgeOrder cfg))
  cleanups : Thunk (Cleanups cfg)

private def Renaming.edgeOrder (r : Renaming s) (pc : Nat) : ST s (EdgeOrder r.cfg pc) := do
  if let some plan := (← r.edges.get).get? pc then return plan
  let incoming := r.cfg.predecessors[pc]!
  let plan : EdgeOrder r.cfg pc := ⟨(incoming.reverse,incoming.length),rfl⟩
  r.edges.modify (·.insert pc plan)
  return plan

private structure Current (cfg : CFG) where
  pc : Nat
  chain : Chain cfg pc
  saved : Chains cfg

@[inline] private def Current.at? (c : Current cfg) (pc : Nat) : Option (Chain cfg pc) :=
  if h : c.pc = pc then some (h ▸ c.chain)
  else if c.saved.isEmpty then none else c.saved.get? pc

/-- Two forward edges may be separated by ordinary writes. Extend
    the same last-write index over the intervening block. -/
private def Chain.through (c : Chain cfg pc) (last : Nat) : Chain cfg last :=
  if done : pc = last then done ▸ c else
  match path : cfg.predecessors[pc+1]! with
  | [.from prev via] =>
    if h : prev = pc ∧ pc < last then
      Chain.through (c.extend (pc+1) (.inl ⟨via, by simpa only [h.1] using path⟩)) last
    else beginChain cfg last
  | _ => beginChain cfg last
termination_by last - pc

/-- Keep the reaching name through branches and loops until the next
    write. Resume the ordinary search there for any slot changed en route. -/
private def Chain.across {start : Nat} (prior : Chain cfg start) (saved : Chains cfg) (pc : Nat) : Current cfg := Id.run do
  let rule := indexed pc
  let some region := coverRegion? (whole:=true) rule cfg start pc start (beginRegion rule cfg start prior.writes)
    | return ⟨pc,beginChain cfg pc,saved⟩
  let next : Chain cfg pc := ⟨prior.start,region.writes,by
    intro i v src
    by_cases hit : region.writes[i]? = some pc
    · simpa only [hit,Option.getD_some] using src
    obtain ⟨same,walk⟩ := region.kept i _ ⟨rfl,hit⟩
    rw [← same.1] at src
    exact (walk v (prior.back i v src)).1 pc region.ordered (by omega)⟩
  return ⟨pc,next,saved⟩

private def Chain.next (prior : Chain cfg head) (saved : Chains cfg)
    (pc : Nat) (p : {prev // Follows cfg pc prev}) : Current cfg :=
  ⟨pc,(prior.through p.val).extend pc p.property,saved⟩

/-- Resume after a forward join, a completed loop or intervening
    guards. Active loop headers still need their incoming names. -/
private def regionExit (cfg : CFG) (start pc : Nat) : Bool :=
  match cfg.predecessors[pc]! with
  | edges@(.from _ .success :: _ :: _) => edges.all (within start pc)
  | [.from test side] =>
    let header := cfg.heads[test]!
    if _h : header < pc ∧ test+1 = pc then
      (start != 0 && header == start) || (start < header && regionExit cfg start header)
    else match cfg.predecessors[header]! with
      | .from back .success :: _ :: _ => (side matches .refusal) && start ≤ header && header ≤ back && back < pc
      | _ => false
  | _ => false
termination_by pc

private def Renaming.takeChain (r : Renaming s) (pc : Nat) : ST s (Chain r.cfg pc) :=
  r.chains.modifyGet fun seen =>
    (seen.getD pc (beginChain r.cfg pc),seen.erase pc)

/-- A deferred release can jump out of a forward block and straight
    back to its continuation. Include both edges in the write index. -/
private def Renaming.previousPair? (r : Renaming s) (pc : Nat) : ST s (Option (Chain r.cfg pc)) := do
  match back : r.cfg.predecessors[pc]! with
  | [.from tail side] =>
    if tail ≤ pc then return none
    let some p := parent? r.cfg tail | return none
    unless p.val < pc do return none
    let prior ← r.takeChain r.cfg.heads[p.val]!
    let release := (prior.through p.val).extend tail p.property
    return some (release.extend pc (.inl ⟨side,back⟩))
  | _ =>
    if (parent? r.cfg pc).isSome then return some (← r.takeChain pc)
    return none

private def Renaming.advance (r : Renaming s) (pc : Nat) (c : Current r.cfg) : ST s (Current r.cfg) := do
  let some p := parent? r.cfg pc | return c
  let head := r.cfg.heads[p.val]!
  if r.cfg.predecessors[pc]! matches [_] then
    -- Keep the index at the last writing instruction while traversing
    -- control edges. A subsequent join can carry it across both arms.
    let effect := r.cfg.effects[p.val]!
    if effect.success.isEmpty && effect.refusal.isEmpty then return c
    if h : c.pc = head ∧ head ≠ 0 then return (h.1 ▸ c.chain).next c.saved pc p
    if regionExit r.cfg c.pc head then return c.chain.across c.saved pc
    unless (parent? r.cfg head).isSome && (r.cfg.predecessors[head]! matches [_]) do return c
    let saved := match r.cfg.predecessors[c.pc]! with
      | [.from prev _] =>
        if r.cfg.heads[prev]! == c.chain.start then c.saved else c.saved.insert c.pc c.chain
      | _ => c.saved
    return (beginChain r.cfg head).next saved pc p
  let some prior ← r.previousPair? head | return c
  r.chains.modify (·.insert pc ((prior.through p.val).extend pc p.property))
  return c

private def Chain.earlier? (chain : Chain cfg pc) (i : Nat) :
    Option {prev // ∀ v, Named cfg prev i v → Named cfg pc i v} := do
  let start := chain.writes[i]?.getD chain.start
  guard (start != pc)
  return ⟨start,chain.back i⟩

/-- Pairs from one instruction use the forward index. A backward jump
    to a refusal handler can use the shared cleanup paths instead. -/
@[inline] private def Renaming.earlier? (r : Renaming s) (pc i : Nat) (a b : Edge) :
    ST s (Option {prev // ∀ v, Named r.cfg prev i v → Named r.cfg pc i v}) := do
  let .from later out := a | return none
  let .from prev via := b | return none
  if later == prev then
    return ((← r.chains.get).get? pc).bind (·.earlier? i)
  unless pc < later && (out matches .success) && (via matches .refusal) do return none
  let paths := r.cleanups.get
  if paths.isEmpty then return none
  let some p := paths.get? pc | return none
  if h : p.writes.contains i = false then return some ⟨p.start,p.kept i h⟩
  return none

/-- Use the incoming edge at the last change without storing an extra
    binding at an intermediate block where the operand is never read. -/
@[inline] private def Current.origin (c : Current cfg) (pc i : Nat)
    (one : cfg.predecessors[pc]! = [e]) : {edge // ∀ v, Incoming cfg edge i v → Named cfg pc i v} :=
  let fallback := ⟨cfg.sharedIncoming[pc]!,fun _ src => Named.earlier one src⟩
  match (c.at? pc).bind (·.earlier? i) with
  | none => fallback
  | some prior =>
    match order : cfg.predecessors[prior.val]! with
    | [edge] => ⟨edge,fun v h => prior.property v (.sole order h)⟩
    | _ => fallback

/-- Consecutive exits can carry the same untouched operand to a common
    continuation. Only one predecessor needs a recursive lookup. -/
@[inline] private def reuses? (cfg : CFG) (slot : Nat) (later prior : Edge) :
    Option (PLift (∀ v, Incoming cfg prior slot v → Incoming cfg later slot v)) :=
  match later,prior with
  | .from pc out,.from prev back =>
    match path : cfg.predecessors[cfg.heads[pc]!]! with
    | [.from src via] =>
      if h : src = prev ∧ (cfg.effects[pc]!.definition out slot).isNone ∧
          (cfg.previous pc slot).isNone ∧ (cfg.effects[src]!.definition via slot).isNone ∧
          (cfg.effects[prev]!.definition back slot).isNone then
        some ⟨by
          obtain ⟨rfl,last,block,first,old⟩ := h
          intro v prior
          simp only [Option.isNone_iff_eq_none] at last block first old
          exact .kept last (.head block (.sole path (.kept first (kept old prior))))⟩
      else none
    | _ => none
  | _, _ => none

private abbrev Sources (cfg : CFG) (i : Nat) (rows : List (Edge × Value)) :=
  ∀ e v, (e,v) ∈ rows → Incoming cfg e i v

-- State the required order as a predicate so recursive reads do not
-- construct a second reversed edge list solely to pass as an index.
private abbrev Rows (cfg : CFG) (i : Nat) (order : List Edge → Prop) :=
  {rows : List (Edge × Value) // order (rows.map Prod.fst) ∧ Sources cfg i rows}

private abbrev Held (cfg : CFG) (i : Nat) (es : List Edge) (e : Edge) :=
  ∀ v, Incoming cfg e i v → ∀ k ∈ es, Incoming cfg k i v

private def close (e : Edge) (es : List Edge) (value : InputName cfg e slot)
    (seen : List (Edge × Value)) (done : Sources cfg slot seen)
    (held : Held cfg slot es e) :
    Rows cfg slot (· = (e::es) ++ seen.map Prod.fst) :=
  ⟨(e,value.val) :: (es.map (fun k => (k,value.val)) ++ seen), by
    refine ⟨by simp [Function.comp_def],?_⟩
    intro k v h
    rcases List.mem_cons.mp h with eq|tail
    · cases eq; exact value.property
    rcases List.mem_append.mp tail with before|after
    · obtain ⟨j,mem,eq⟩ := List.mem_map.mp before
      cases eq
      exact held value.val value.property _ mem
    exact done _ _ after⟩

@[specialize] private def grouped {cfg : CFG} {slot : Nat} {s : Type}
    (read : (e : Edge) → ST s (InputName cfg e slot)) (todo : List Edge) (head : Edge)
    (es : List Edge) (held : Held cfg slot es head)
    (seen : List (Edge × Value)) (done : Sources cfg slot seen)
    {order : List Edge → Prop} (keys : order (todo.reverse ++ (head::es) ++ seen.map Prod.fst)) : ST s (Rows cfg slot order) :=
  match todo with
  | [] => do
    let row := close head es (← read head) seen done held
    return ⟨row.val,by simpa [row.property.1] using keys,row.property.2⟩
  | next :: rest => do
    if let some step := reuses? cfg slot head next then
      have prior : Held cfg slot (head::es) next := by
        intro v value k present
        rcases List.mem_cons.mp present with rfl|tail
        · exact step.down v value
        exact held v (step.down v value) _ tail
      grouped read rest next (head::es) prior seen done (by simpa [List.reverse_cons,List.append_assoc] using keys)
    else
      let row := close head es (← read head) seen done held
      grouped read rest next [] (by simp [Held]) row.val row.property.2 (by
        simpa [row.property.1,List.reverse_cons,List.append_assoc] using keys)

@[inline] private def rows {cfg : CFG} {slot : Nat}
    (read : (e : Edge) → ST s (InputName cfg e slot)) (later prior : Edge) (rest : List Edge) :
    ST s (Rows cfg slot (· = (later::prior::rest).reverse)) :=
  match rest with
  | next :: tail =>
    grouped (order := (· = (later::prior::next::tail).reverse)) read (prior::next::tail) later [] (by simp [Held]) []
      (by simp [Sources]) (by simp)
  | [] => do
    let pair (a : InputName cfg prior slot) (b : InputName cfg later slot) :
        Rows cfg slot (· = [prior,later]) :=
      ⟨[(prior,a.val),(later,b.val)],rfl,by
        simpa [Sources,or_imp,forall_and] using And.intro a.property b.property⟩
    -- Read an earlier refusal first so the cleanup can reuse its name.
    if prior matches .from _ .refusal then
      let a ← read prior
      return pair a (← read later)
    let b ← read later
    return pair (← read prior) b

@[inline] private def Renaming.find (r : Renaming s) (pc slot : Nat) :
    ST s (Option (Name r.cfg pc slot)) := do
  let value := (← r.values.get).find pc slot
  if let some v := value then
    if let .param owner _ := v.val then r.parameterReads.modify (·.modify owner (· + 1))
  return value

@[inline] private def Renaming.record (r : Renaming s) (pc slot : Nat) (v : Name r.cfg pc slot) :
    ST s (Name r.cfg pc slot) := do
  r.values.modify (·.record pc slot v)
  return v

/-- Install the parameter before following backedges. Only a common
    incoming value needs to replace the provisional binding. -/
@[inline] private def Renaming.join (r : Renaming s) (pc slot : Nat)
    (order : r.cfg.predecessors[pc]! = a :: b :: rest)
    (fromEdge : (e : Edge) → ST s (InputName r.cfg e slot)) : ST s (Name r.cfg pc slot) := do
  let key := Value.param pc slot
  let provisional ← r.record pc slot ⟨key,.parameter⟩
  let before := (← r.parameterReads.get)[pc]!
  let incoming ← rows fromEdge a b rest
  have next : incoming.val.map Prod.fst = r.cfg.predecessors[pc]!.reverse := by rw [order]; exact incoming.property.1
  let result := key.commonBy? Prod.snd incoming.val
  -- A recursive lookup can use the provisional name before this
  -- join resolves. Keep its substitution in that case. Counting
  -- reads per block also covers nested queries of other slots.
  if result.isNone || before != (← r.parameterReads.get)[pc]! then
    let ⟨plan,agrees⟩ ← r.edgeOrder pc
    have packed : Supplied r.cfg (Parameter.pack key plan.1 plan.2 incoming.val) := by
      have length : r.cfg.predecessors[pc]!.length = incoming.val.length := by
        simpa using (congrArg List.length next).symm
      rw [agrees,←next,length]
      exact .pack _ _ _ next incoming.property.2
    r.parameters.modify (·.push key plan incoming.val packed)
  match common : result with
  | some v => r.record pc slot ⟨v,.common _ next incoming.property.2 common⟩
  | none => return provisional

@[inline] private def Recent.at? (last : Option (Recent cfg)) (pc slot : Nat) : Option (Name cfg pc slot) := do
  let hit ← last
  if known : hit.pc = pc ∧ hit.slot = slot then
    some ⟨hit.value.val,by simpa only [known.1,known.2] using hit.value.property⟩
  else none

/-- Resolve reaching definitions and memoize only demanded homes and joins. -/
private partial def Renaming.read (r : Renaming s) (chain : Current r.cfg) (pc slot : Nat) : ST s (Name r.cfg pc slot) := do
  if hold : r.cfg.fixedInputs[slot]! then return ⟨.input slot,.fixed hold⟩
  if let some v := ← r.find pc slot then return v
  let head := r.cfg.heads[pc]!
  match hit : r.cfg.previous pc slot with
  | some (_, .value v) => r.record pc slot ⟨v,.write hit⟩
  | some (atPC, .copy src) =>
    let v ← Renaming.read r chain atPC src
    r.record pc slot ⟨v.val,.copied hit v.property⟩
  | none =>
    if head != pc then
      let v ← Renaming.read r chain head slot
      return ← r.record pc slot ⟨v.val,.head hit v.property⟩
    match order : r.cfg.predecessors[pc]! with
    | [] => r.record pc slot ⟨.vacant,.orphan order⟩
    | [_] =>
      let origin := chain.origin pc slot order
      let v ← follow origin.val none origin.val (fun h => h)
      r.record pc slot ⟨v.val,origin.property _ v.property⟩
    | a::b::_ =>
      if let some prior ← r.earlier? pc slot a b then
        let v ← Renaming.read r chain prior.val slot
        return ← r.record pc slot ⟨v.val,prior.property _ v.property⟩
      r.join pc slot order fun first => do
        let last := (← r.recent.get)[slot]!
        let value ← follow first last first (fun proof => proof)
        if let some hit := Recent.refused? slot first value then
          r.recent.modify (·.set! slot (some hit))
        return value
where
  -- Walk unchanged single edges in tail position. The proof takes a name
  -- at the current edge back to the one the caller requested.
  follow (first : Edge) (last : Option (Recent r.cfg)) (edge : Edge)
      (back : ∀ {v}, Incoming r.cfg edge slot v → Incoming r.cfg first slot v) :
      ST s (InputName r.cfg first slot) := do
    match edge with
    | .entry => return ⟨if r.cfg.entry[slot]! then .input slot else .vacant,back .entry⟩
    | .from prev exit =>
      match h : r.cfg.effects[prev]!.definition exit slot with
      | some (.value v) => return ⟨v,back (.write h)⟩
      | some (.copy src) =>
        let v ← Renaming.read r chain prev src
        return ⟨v.val,back (.copied h v.property)⟩
      | none =>
        -- An incoming operand can cross many unchanged edges. Only joins
        -- and actual IR uses need a binding in the persistent SSA table.
        match (← r.find prev slot).orElse (fun _ => Recent.at? last prev slot) with
        | some v => return ⟨v.val,back (.kept h v.property)⟩
        | none =>
          match hit : r.cfg.previous prev slot with
          | some (_, .value v) => return ⟨v,back (.kept h (.write hit))⟩
          | some (atPC, .copy src) =>
            let v ← Renaming.read r chain atPC src
            return ⟨v.val,back (.kept h (.copied hit v.property))⟩
          | none =>
            let head := r.cfg.heads[prev]!
            match one : r.cfg.predecessors[head]! with
            | [_] =>
              let origin := chain.origin head slot one
              follow first last origin.val (fun src => back (.kept h (.head hit (origin.property _ src))))
            | _ =>
              let v ← Renaming.read r chain head slot
              return ⟨v.val,back (.kept h (.head hit v.property))⟩

def nameValues (cfg : CFG) (size : Nat) : Renamed cfg × Parameter.Batch := runST fun s => do
  let effects := cfg.effects
  let names : Renaming s := ⟨cfg, ← ST.mkRef {}, ← ST.mkRef (Stored.empty size), ← ST.mkRef Parameters.empty,
    ← ST.mkRef (Array.replicate cfg.entry.size none), ← ST.mkRef (Array.replicate size 0), ← ST.mkRef {},
    Thunk.mk fun _ => Cleanup.index cfg⟩
  -- Only copies and block parameters can acquire a different storage home.
  -- Remember those uses in source order while their definitions are in hand.
  let mut homeUses := #[]
  let mut chain : Current cfg := ⟨0,beginChain cfg 0,{}⟩
  for h : pc in [:effects.size] do
    if cfg.heads[pc]! == pc then chain ← names.advance pc chain
    for i in effects[pc].reads do
      if cfg.fixedInputs[i]! then continue
      let v := (← names.read chain pc i).val
      if (v matches .param ..) || v.home?.any (· != i) then
        homeUses := homeUses.push (pc,i,v)
  let parameters ← names.parameters.get
  let first := parameters.simplify
  for (pc,i,v) in homeUses do
    let value := first.table.resolveParameter v
    if let some other := value.home? then
      if i != other then discard <| names.read chain pc other
  let allParams ← names.parameters.get
  let a := if allParams.val.size == parameters.val.size then first else allParams.simplify
  let raw ← names.values.get
  let values := raw.rename a
  let ps := allParams.batch
  let params := if a.table.isEmpty then ps else ps.rename a.table.contains a.table.resolveParameter
  return (values,params)

end Vive.Core.SSA.Builder
