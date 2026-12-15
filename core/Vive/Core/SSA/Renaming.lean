-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.TreeMap.Lemmas
import Vive.Core.IR.Occupancy
import Vive.Core.SSA.Saved

namespace Vive.Core.SSA.Builder

private theorem Named.uniform (order : cfg.predecessors[pc]! = e :: es)
    (first : Incoming cfg e i v) (rest : ∀ k ∈ es, Incoming cfg k i v) : Named cfg pc i v := by
  by_cases self : v = .param pc i
  · rw [self]; exact .parameter
  let rows := (e :: es).reverse.map (fun k => (k,v))
  refine .common rows (by simp [rows,order,Function.comp_def]) ?_ ?_
  · simp [rows,or_imp,forall_and,first]
    rintro _ _ k mem rfl rfl
    exact rest _ mem
  · cases h : (e :: es).reverse with
    | nil => simp at h
    | cons k ks =>
      simp only [rows,h,List.map_cons]
      simp [Value.commonBy?,self,List.all_eq_true]

private def Follows (cfg : CFG) (pc prev : Nat) :=
  (∃ via, cfg.predecessors[pc]! = [.from prev via]) ∨
    (∃ x y, cfg.predecessors[pc]! = [.from prev x,.from prev y])

-- Branches and delayed releases share unchanged entries from this index.
private abbrev Writes := Std.TreeMap Nat Nat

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

@[inline] private def indexed (pc start : Nat) : Changes Writes Nat where
  kept s i tag := s.getD i start = tag ∧ tag ≠ pc
  write s k := ⟨s.insert k pc,fun i tag h => by
    have ne : k ≠ i := by rintro rfl; simp at h; exact h.2 h.1.symm
    exact ⟨by simpa [Std.TreeMap.getD_insert,ne] using h,ne.symm⟩⟩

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
      exact ⟨h,by simp [List.lookup,beq_false_of_ne ne,rest]⟩⟩

private abbrev Unchanged (cfg : CFG) (pc i : Nat) (v : Value) :=
  Named cfg pc i v ∧ ∀ side, Incoming cfg (.from pc side) i v

/-- Index writes on both exits. Any surviving name reaches every edge. -/
@[inline] private def Changes.mark (rule : Changes α β) (cfg : CFG) (pc : Nat) (seen : α) :
    {ws : α // ∀ i tag, rule.kept ws i tag → rule.kept seen i tag ∧
      ∀ v, Named cfg pc i v → Unchanged cfg pc i v} :=
  let yes := rule.add seen cfg.effects[pc]!.success
  let no := rule.add yes.val cfg.effects[pc]!.refusal
  ⟨no.val,fun i tag h => by
    obtain ⟨h,onNo⟩ := no.property i tag h
    obtain ⟨miss,onYes⟩ := yes.property i tag h
    refine ⟨miss,fun _ src => ⟨src,fun side => .kept ?_ src⟩⟩
    cases side <;> first | exact onYes | exact onNo | rfl⟩

private structure Chain (cfg : CFG) (pc : Nat) where
  start : Nat
  writes : Writes
  back : ∀ i v, Named cfg (writes.getD i start) i v → Named cfg pc i v

private def beginChain (cfg : CFG) (pc : Nat) : Chain cfg pc :=
  ⟨pc,{},by simp⟩

private def Chain.extend (prior : Chain cfg prev) (pc : Nat)
    (order : Follows cfg pc prev) : Chain cfg pc :=
  let out := (indexed pc prior.start).mark cfg prev prior.writes
  ⟨prior.start,out.val,by
    intro i v src
    by_cases hit : out.val.getD i prior.start = pc
    · rwa [hit] at src
    obtain ⟨same,step⟩ := out.property i _ ⟨rfl,hit⟩
    rw [← same.1] at src
    have reached := (step v (prior.back i v src)).2
    rcases order with ⟨via,one⟩ | ⟨x,y,both⟩
    · exact .sole one (reached via)
    · exact Named.uniform both (reached x) (by simpa using reached y)⟩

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

/-- Walk a failure tail in reverse. Gather only the writes on its
    success edges, then apply them to the earlier cleanup's mask. -/
private def Cleanup.incoming? (cfg : CFG) (seen : Cleanups cfg) (root : Nat)
    (edge : Edge) : Option (Path cfg (Incoming cfg edge)) :=
  walk edge [] (fun _ _ _ v => v)
where
  walk (e : Edge) (after : List (Nat × Definition))
      (back : ∀ i v, after.lookup i = none → Incoming cfg e i v → Incoming cfg edge i v) :
      Option (Path cfg (Incoming cfg edge)) :=
    match e with
    | .entry => none
    | .from pc side =>
      let effects := cfg.effects[pc]!
      let here := match side with
        | .success => effects.success
        | .refusal => effects.refusal
        | .preflight => []
      let writes := here ++ after
      have step : ∀ i v, writes.lookup i = none → Named cfg pc i v → Incoming cfg edge i v := by
        intro i v miss src
        simp only [writes,List.lookup_append,Option.or_eq_none] at miss
        refine back i v miss.2 (.kept ?_ src)
        cases side <;> exact miss.1
      let finish (c : Cleanup cfg pc) : Path cfg (Incoming cfg edge) :=
        let out := masked.add c.writes writes
        ⟨c.start,out.val,fun i h v src => by
          obtain ⟨miss,keep⟩ := out.property i () h
          exact step i v keep (c.kept i miss v src)⟩
      match side with
      | .refusal =>
        let mask : Occupancy := if cfg.entry.size ≤ 64 then .narrow 0 else .wide {}
        some (finish ⟨pc,mask,fun _ _ _ src => src⟩)
      | .success =>
        if pc ≤ root then none
        else match seen.get? pc with
        | some c => some (finish c)
        | none =>
          match order : cfg.predecessors[pc]! with
          | [prev] =>
            if _h : successRank prev < pc+1 then
              walk prev writes (fun i v h x => step i v h (.sole order x))
            else none
          | _ => none
      | .preflight => none
  termination_by successRank e

@[inline] private def within (start stop : Nat) : Edge → Bool
  | .from k _ => start ≤ k && k < stop
  | .entry => false

private def allWithin (start stop : Nat) : List Edge → Bool
  | [] => true
  | e :: es => within start stop e && allWithin start stop es

private theorem within_of (h : allWithin start stop es) : ∀ e ∈ es, within start stop e := by
  induction es <;> simp_all [allWithin]

private theorem Named.backedge (order : cfg.predecessors[pc]! = [back,first])
    (initial : Incoming cfg first i v) (loop : Incoming cfg back i (.param pc i)) : Named cfg pc i v := by
  by_cases self : v = .param pc i
  · rw [self]; exact .parameter
  refine .common [(first,v),(back,.param pc i)] (by simp [order]) ?_ ?_
  · simpa [or_imp,forall_and] using And.intro initial loop
  · simp [Value.commonBy?,self]

private abbrev Prefix (cfg : CFG) (start stop i : Nat) (v : Value) :=
  ∀ j, start ≤ j → j < stop → Unchanged cfg j i v

private theorem Prefix.inputs (p : Prefix cfg start stop i v) (inside : allWithin start stop es) :
    ∀ e ∈ es, Incoming cfg e i v := by
  intro e mem
  have h := within_of inside e mem
  rcases e with _ | ⟨pc,out⟩
  · contradiction
  simp [within] at h
  exact (p pc h.1 h.2).2 out

private structure Carries (cfg : CFG) (start stop i : Nat) (v : Value) : Prop where
  first : Named cfg start i v
  last : Named cfg stop i v
  body : Prefix cfg start stop i v

private theorem Carries.atSite (src : Named cfg pc i v) : Carries cfg pc pc i v :=
  ⟨src,src,fun _ _ _ => by omega⟩

private structure Region (rule : Changes α β) (cfg : CFG) (start stop : Nat) (seen : Nat → β → Prop) where
  writes : α
  kept : ∀ i tag, rule.kept writes i tag → seen i tag ∧
    ∀ v, Named cfg start i v → Carries cfg start stop i v

private def beginRegion (rule : Changes α β) (cfg : CFG) (start : Nat) (ws : α) : Region rule cfg start start (rule.kept ws) :=
  ⟨ws,fun _ _ h => ⟨h,fun _ src => Carries.atSite src⟩⟩

/-- Include both exits of the last site before stepping into its successor. -/
private def Region.leave {rule : Changes α β} (r : Region rule cfg start k initial) :
    {ws : α // ∀ i tag, rule.kept ws i tag → initial i tag ∧
      ∀ v, Named cfg start i v → Prefix cfg start (k+1) i v} :=
  let out := rule.mark cfg k r.writes
  ⟨out.val,fun i tag h => by
    obtain ⟨h,step⟩ := out.property i tag h
    obtain ⟨miss,walk⟩ := r.kept i tag h
    refine ⟨miss,fun v src => ?_⟩
    obtain ⟨_,last,earlier⟩ := walk v src
    intro j lo hi
    by_cases endSite : j = k
    · subst j; exact step v last
    exact earlier j lo (by omega)⟩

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
    have param := (body _ .parameter).last
    exact body v (Named.backedge order src (.kept onBack param))⟩

/-- A site's earlier inputs either determine its name directly or
    enter a loop whose body must preserve the name on the backedge. -/
private inductive Arrival (cfg : CFG) (start k : Nat) where
  | direct (edges : List Edge) (within : allWithin start k edges)
      (reach : ∀ i v, (∀ e ∈ edges, Incoming cfg e i v) → Named cfg k i v)
  | loop (back : Nat) (first : Edge) (within : allWithin start k [first])
      (order : cfg.predecessors[k]! = [.from back .success,first])

@[inline] private def arrive? (cfg : CFG) (start k : Nat) : Option (Arrival cfg start k) :=
  match fork : cfg.predecessors[k]! with
  | e :: es =>
    if h : allWithin start k (e :: es) then
      some (.direct (e :: es) h fun _ _ all =>
        Named.uniform fork (all e (by simp)) (fun _ m => all _ (List.mem_cons_of_mem _ m)))
    else match edge : e,tail : es with
      | .from back .success,[first] =>
        if h : within start k first ∧ k ≤ back then
          some (.loop back first (by simpa [allWithin] using h.1) (by simpa only [edge,tail] using fork))
        else none
      | _,_ => none
  | [] => none

/-- Each pending header remembers the enclosing interval and how
    every name preserved so far reaches the loop's entering edge. -/
private inductive OpenLoops {β : Type} (cfg : CFG) (start stop : Nat)
    (initial : Nat → β → Prop) : Nat → Nat → (Nat → β → Prop) → Nat → Type where
  | root : OpenLoops cfg start stop initial start stop initial 0
  | body {outer last pc back here seen n e}
      (order : cfg.predecessors[pc]! = [.from back .success,e])
      (enter : ∀ i tag, seen i tag → here i tag ∧
        ∀ v, Named cfg outer i v → Prefix cfg outer pc i v ∧ Incoming cfg e i v)
      (rest : OpenLoops cfg start stop initial outer last here n) :
      OpenLoops cfg start stop initial pc back seen (n+1)

/-- Scan sites in source order. Closing a backedge restores the
    enclosing interval without a recursive call through the body. -/
private def coverRegion? (rule : Changes α β) (cfg : CFG) (start stop : Nat) (ws : α) :
    Option (Region rule cfg start stop (rule.kept ws)) :=
  walk .root (beginRegion rule cfg start ws)
where
  walk {first last pos seen n}
      (pending : OpenLoops cfg start stop (rule.kept ws) first last seen n)
      (current : Region rule cfg first pos seen) : Option (Region rule cfg start stop (rule.kept ws)) :=
    if done : pos = last then
      match (generalizing := true) pending with
      | .root => some (done ▸ current)
      | .body order enter rest =>
        let loop := current.loop (done.symm ▸ order)
        walk (pos:=pos) rest ⟨loop.val,fun i tag h => by
          obtain ⟨h,reach⟩ := loop.property i tag h
          obtain ⟨miss,before⟩ := enter i tag h
          refine ⟨miss,fun v src => ?_⟩
          obtain ⟨path,input⟩ := before v src
          obtain ⟨_,last,body⟩ := reach v input
          refine ⟨src,last,fun j low high => ?_⟩
          by_cases left : j < first
          · exact path j low left
          · exact body j (by omega) high⟩
    else
      let pc := pos+1
      if _more : pc ≤ last ∧ pc < cfg.predecessors.size then
        let before := current.leave
        match arrive? cfg first pc with
        | some (.direct _ inside reach) =>
          walk (pos:=pc) pending ⟨before.val,fun i tag h => by
            obtain ⟨h,next⟩ := before.property i tag h
            exact ⟨h,fun v src => ⟨src,reach i v ((next v src).inputs inside),next v src⟩⟩⟩
        | some (.loop back _ inside order) =>
          if back ≤ last then
            walk (.body order (fun i tag h => by
              obtain ⟨h,next⟩ := before.property i tag h
              exact ⟨h,fun v src => ⟨next v src,(next v src).inputs inside _ (by simp)⟩⟩) pending)
              (beginRegion rule cfg pc before.val)
          else none
        | none => none
      else none
  termination_by (cfg.predecessors.size - pos,n)
  decreasing_by
    · exact Prod.Lex.right _ (Nat.lt_succ_self _)
    all_goals apply Prod.Lex.left; omega

private structure CleanupInputs (cfg : CFG) (k : Nat) (ws : Occupancy) where
  edges : List Edge
  earlier : allWithin 0 k edges
  writes : Occupancy
  kept : ∀ i, writes.contains i = false → ws.contains i = false ∧
    ∀ v, (∀ e ∈ edges, Incoming cfg e i v) → Named cfg k i v

@[inline] private def enterCleanup? (cfg : CFG) (k : Nat) (ws : Occupancy) :
    Option (CleanupInputs cfg k ws) := do
  match ← arrive? cfg 0 k with
  | .direct edges inside reach => return ⟨edges,inside,ws,fun i h => ⟨h,reach i⟩⟩
  | .loop back first inside order =>
    let body ← coverRegion? masked cfg k back ws
    let loop := body.loop order
    return ⟨[first],inside,loop.val,fun i h =>
      let kept := loop.property i () h
      ⟨kept.1,fun v all => (kept.2 v (all first (by simp))).first⟩⟩

private abbrev Needs (cfg : CFG) (top stop : Nat) (sites : Array Bool) (i : Nat) (v : Value) :=
  ∀ j, j < stop → sites[top-j]? = some true → Unchanged cfg j i v

/-- Earlier sites are stored farther from the latest entering edge.
    New predecessors can extend the interval on demand. -/
@[inline] private def request (sites : Array Bool) (rank : Nat) :
    {next : Array Bool // next[rank]? = some true ∧ ∀ j : Nat, sites[j]? = some true → next[j]? = some true} :=
  if h : rank < sites.size then
    ⟨sites.set rank true h,by simp,fun j old => by simp [Array.getElem?_set,old]⟩
  else
    let more := if rank = sites.size then sites else Array.rightpad rank false sites
    have size : more.size = rank := by unfold more; split <;> simp_all
    ⟨more.push true,by simp [←size],fun j old => by
      obtain ⟨lt,val⟩ := Array.getElem?_eq_some_iff.mp old
      simp only [Array.getElem?_push,show j < more.size by omega,if_pos]
      unfold more
      split <;> simp [Array.getElem?_append,lt,old]⟩

private def enterSites (cfg : CFG) (top : Nat) (sites : Array Bool) (edges : List Edge)
    (earlier : allWithin 0 stop edges) :
    {next : Array Bool // ∀ i v, Needs cfg top stop next i v →
      Needs cfg top stop sites i v ∧ ∀ e ∈ edges, Incoming cfg e i v} :=
  match edges with
  | [] => ⟨sites,by simp⟩
  | .entry :: _ => by simp [allWithin,within] at earlier
  | .from k side :: rest =>
    have h : k < stop ∧ allWithin 0 stop rest := by simpa [allWithin,within] using earlier
    let one := request sites (top-k)
    let next := enterSites cfg top one.val rest h.2
    ⟨next.val,fun i v names => by
      obtain ⟨now,other⟩ := next.property i v names
      refine ⟨fun j lo mem => now j lo (one.property.2 _ mem), fun e mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (now k h.1 one.property.1).2 side
      · exact other e mem⟩

/-- Early successes can drop owners that sibling refusals still need.
    Work back from the cleanup edges, visiting only the sites needed
    to justify a common name. -/
private def Cleanup.extend? (cfg : CFG) (seen : Cleanups cfg) (pc : Nat) : Option (Cleanup cfg pc) := do
  match order : cfg.predecessors[pc]! with
  | e :: rest =>
    let some (.from start .refusal) := rest.getLast? | none
    guard (start < pc)
    let p ← Cleanup.incoming? cfg seen pc e
    -- A backedge from a refusal in the loop body supplies no
    -- earlier origin for the header itself.
    guard (p.start < pc)
    let some (.from last _) := rest.head? | none
    let top := max p.start last
    if within : allWithin 0 (top+1) rest then
      let span := top - min start p.start + 1
      let origin := request (Array.replicate span false) (top-p.start)
      let inputs := enterSites cfg top origin.val rest within
      walk top top (by omega) inputs.val p.writes fun i miss v names => by
        obtain ⟨src,others⟩ := inputs.property i v names
        exact Named.uniform order (p.kept i miss v (src p.start (by omega) origin.property.1).1) others
    else none
  | [] => none
where
  walk (top k : Nat) (bound : k ≤ top) (sites : Array Bool) (ws : Occupancy)
      (complete : ∀ i, ws.contains i = false → ∀ v, Needs cfg top (k+1) sites i v → Named cfg pc i v) :
      Option (Cleanup cfg pc) :=
    if skip : 0 < k ∧ sites[top-k]? ≠ some true then
      walk top (k-1) (by omega) sites ws fun i h v names => complete i h v fun j lt m => by
        have ne : j ≠ k := by rintro rfl; exact skip.2 m
        exact names j (by omega) m
    else
      let out := masked.mark cfg k ws
      have finish : ∀ i, out.val.contains i = false → ∀ v, Needs cfg top k sites i v →
          Named cfg k i v → Named cfg pc i v := by
        intro i miss v names here
        obtain ⟨h,step⟩ := out.property i () miss
        refine complete i h v fun j lt mem => ?_
        by_cases same : j = k
        · subst j; exact step v here
        · exact names j (by omega) mem
      if prior : 0 < k ∧ top-k+1 < sites.size then
        match enterCleanup? cfg k out.val with
        | some before =>
          let req := enterSites cfg top sites before.edges before.earlier
          walk top (k-1) (by omega) req.val before.writes fun i h v names => by
            obtain ⟨miss,reach⟩ := before.kept i h
            obtain ⟨others,inputs⟩ := req.property i v (fun j lt => names j (by omega))
            exact finish i miss v others (reach v inputs)
        | none => do
          -- A nested release can jump back from beyond this interval.
          let nested ← seen.get? k
          if lo : nested.start < k then
            let next := request sites (top-nested.start)
            let both := Occupancy.narrow (out.val.mask ||| nested.writes.mask)
            walk top (k-1) (by omega) next.val both fun i h v names => by
              simp [both,Nat.testBit_or] at h
              exact finish i h.1 v (fun j lt m => names j (by omega) (next.property.2 _ m))
                (nested.kept i h.2 v (names nested.start (by omega) next.property.1).1)
          else none
      else
        some ⟨k,out.val,fun i h v => finish i h v fun j lt mem => by
          have := (Array.getElem?_eq_some_iff.mp mem).1
          omega⟩
  termination_by k

private def Cleanup.index (cfg : CFG) : Cleanups cfg := Id.run do
  let mut seen := {}
  for k in [:cfg.predecessors.size] do
    let pc := cfg.predecessors.size - 1 - k
    if let some summary := Cleanup.extend? cfg seen pc then
      seen := seen.insert pc summary
  return seen

/-- The last arm entered from a test, including a direct jump to
    the merge when the other arm falls through. -/
private def siblingSites (cfg : CFG) : Array Nat := Id.run do
  let mut tests := Array.replicate cfg.predecessors.size 0
  for h : pc in [:cfg.predecessors.size] do
    let incoming := cfg.predecessors[pc]
    let jumps := match incoming with
      | .from last .success :: rest => if last+1 == pc then rest else incoming
      | _ => incoming
    if let [.from test _] := jumps then
      if test+1 < pc then tests := tests.set! cfg.heads[test]! pc
  return tests

/-- A skipped arm rejoins at the sibling entry. A jump across
    a separate sibling reads no operands. -/
@[inline] private def merges (cfg : CFG) (sibling : Nat) : Bool :=
  cfg.effects[sibling-1]!.reads.isEmpty || (cfg.predecessors[sibling]! matches _ :: _ :: _)

private structure Renaming (s : Type) where
  cfg : CFG
  chains : ST.Ref s (Chains cfg)
  values : ST.Ref s (Stored cfg)
  parameters : ST.Ref s (Parameters cfg)
  parameterReads : ST.Ref s (Array Nat)
  edges : ST.Ref s (Std.DHashMap Nat (EdgeOrder cfg))
  cleanups : Thunk (Cleanups cfg)
  siblings : Thunk (Array Nat)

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
  let rule := indexed pc prior.start
  let some region := coverRegion? rule cfg start pc prior.writes
    | return ⟨pc,beginChain cfg pc,saved⟩
  let next : Chain cfg pc := ⟨prior.start,region.writes,by
    intro i v src
    by_cases hit : region.writes.getD i prior.start = pc
    · rwa [hit] at src
    obtain ⟨same,walk⟩ := region.kept i _ ⟨rfl,hit⟩
    rw [← same.1] at src
    exact (walk v (prior.back i v src)).last⟩
  return ⟨pc,next,saved⟩

private def Chain.next (prior : Chain cfg head) (saved : Chains cfg)
    (pc : Nat) (p : {prev // Follows cfg pc prev}) : Current cfg :=
  ⟨pc,(prior.through p.val).extend pc p.property,saved⟩

/-- Resume after a forward join, a completed loop or intervening
    guards. Active loop headers still need their incoming names. -/
private def regionExit (cfg : CFG) (start pc : Nat) : Bool :=
  match cfg.predecessors[pc]! with
  | edges@(.from _ .success :: _ :: _) => allWithin start pc edges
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

/-- A release can run beyond the ordinary return and jump back.
    Carry names across both edges from the block that lent the slots. -/
@[inline] private def deferred? (cfg : CFG) (pc : Nat) :
    Option ((head : Nat) × (Chain cfg head → Chain cfg pc)) := do
  match back : cfg.predecessors[pc]! with
  | [.from tail side] =>
    guard (pc < tail)
    let p ← parent? cfg tail
    guard (p.val < pc)
    return ⟨cfg.heads[p.val]!,fun prev =>
      let release := (prev.through p.val).extend tail p.property
      release.extend pc (.inl ⟨side,back⟩)⟩
  | _ => none

private def Renaming.advance (r : Renaming s) (pc : Nat) (c : Current r.cfg) : ST s (Current r.cfg) := do
  let some p := parent? r.cfg pc |
    -- The site before the sibling can jump across it or fall through
    -- to the same merge. Interior joins keep the enclosing index.
    if let edges@(_ :: _ :: _) := r.cfg.predecessors[pc]! then
      if c.pc != c.chain.start && allWithin c.pc pc edges then
        let sibling := r.siblings.get[c.pc]!
        if sibling != 0 && edges.contains (.from (sibling-1) .success) then
          return c.chain.across c.saved pc
    let some ⟨head,carry⟩ := deferred? r.cfg pc | return c
    let some prev := c.at? head | return c
    return ⟨pc,carry prev,c.saved.insert c.pc c.chain⟩
  let head := r.cfg.heads[p.val]!
  if r.cfg.predecessors[pc]! matches [_] then
    -- Keep the common starting point across a jump into a later join.
    -- When a sibling block ends by reading operands, carry the earlier
    -- writes past it so successive returns can reuse unchanged slots.
    let effect := r.cfg.effects[p.val]!
    if effect.success.isEmpty && effect.refusal.isEmpty then
      let last := pc-1
      if p.val == last then return c
      if r.cfg.effects[last]!.reads.isEmpty then
        -- The loop body may have advanced its own index. Resume from
        -- the entering block when the next site follows the backedge.
        if let [.from back .success,.from entry _] := r.cfg.predecessors[head]! then
          if back == last && entry < head then
            if let some prior := c.at? r.cfg.heads[entry]! then return prior.across c.saved pc
        return c
      if let some prior := c.at? head then return prior.next (c.saved.erase head) pc p
    if h : c.pc = head then return (h ▸ c.chain).next c.saved pc p
    -- Keep the common starting block while either arm can still
    -- jump to the merge. Cover both arms there in one pass.
    if c.pc != c.chain.start then
      let sibling := r.siblings.get[c.pc]!
      if sibling != 0 && merges r.cfg sibling then return c
    if regionExit r.cfg c.pc head then
      -- A fallible operation in the first arm may follow earlier
      -- branches. Its sibling needs the writes up to the last test.
      if let [.from test _] := r.cfg.predecessors[head]! then
        if test + 1 == head then
          let branch := r.cfg.heads[test]!
          let sibling := r.siblings.get[branch]!
          if sibling != 0 then
            let prior := if c.pc == branch then c else c.chain.across c.saved branch
            -- A direct exit or jump needs no separate copy of the index.
            if sibling == pc+1 || merges r.cfg sibling then return prior
            return prior.chain.across (prior.saved.insert prior.pc prior.chain) pc
      return c.chain.across c.saved pc
    unless (parent? r.cfg head).isSome && (r.cfg.predecessors[head]! matches [_]) do return c
    let saved := match r.cfg.predecessors[c.pc]! with
      | [.from prev _] =>
        if r.cfg.heads[prev]! == c.chain.start then c.saved else c.saved.insert c.pc c.chain
      | _ => c.saved
    return (beginChain r.cfg head).next saved pc p
  let prior ← match deferred? r.cfg head with
    | some ⟨source,carry⟩ => pure (carry (← r.takeChain source))
    | none => r.takeChain head
  r.chains.modify (·.insert pc ((prior.through p.val).extend pc p.property))
  return c

private def Chain.earlier? (chain : Chain cfg pc) (i : Nat) :
    Option {prev // ∀ v, Named cfg prev i v → Named cfg pc i v} := do
  let start := chain.writes.getD i chain.start
  guard (start != pc)
  return ⟨start,chain.back i⟩

/-- Forward joins reuse the last-write index. Refusals and jumps
    from a later cleanup share a summary of unchanged slots. -/
@[inline] private def Renaming.earlier? (r : Renaming s) (current : Current r.cfg) (pc i : Nat) (a b : Edge) :
    ST s (Option {prev // ∀ v, Named r.cfg prev i v → Named r.cfg pc i v}) := do
  let .from later out := a | return none
  let .from prev via := b | return none
  if later == prev then
    return ((← r.chains.get).get? pc).bind (·.earlier? i)
  unless (pc < prev || (via matches .refusal)) && (pc < later || (out matches .refusal)) do
    if h : current.pc = pc then return (h ▸ current.chain).earlier? i
    return none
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

private theorem kept (h : cfg.effects[pc]!.definition exit i = none)
    (u : Incoming cfg (.from pc exit) i v) : Named cfg pc i v := by
  cases u <;> simp_all

/-- Carry one resolved name into a sibling cleanup. Copies that read
    another slot start a fresh lookup, and provisional joins stay in
    the ordinary SSA table. -/
private inductive EarlierName (cfg : CFG) (slot : Nat) where
  | unknown
  | saved (pc : Nat) (name : Name cfg pc slot)

@[inline] private def EarlierName.onRefusal (old : EarlierName cfg slot) :
    (e : Edge) → InputName cfg e slot → EarlierName cfg slot
  | .from k .refusal,v =>
    if v.val matches .param .. then old
    else if h : (cfg.effects[k]!.definition .refusal slot).isNone then
      .saved k ⟨v.val,kept (Option.isNone_iff_eq_none.mp h) v.property⟩
    else old
  | _,_ => old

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
    simp [Sources,or_imp,forall_and,value.property]
    refine ⟨?_,done⟩
    rintro _ _ k mem rfl rfl
    exact held _ value.property _ mem⟩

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

/-- An operand is either available or needs an earlier name. Spell
    out ST's result here so Lean can see the recursive continuation. -/
private inductive Lookup (cfg : CFG) (s : Type) (goal : Value → Prop) where
  | done (v : {v // goal v})
  | need (k i : Nat) (near : EarlierName cfg i)
      (resume : Name cfg k i → s → EStateM.Result Empty s (Lookup cfg s goal))

private abbrev Request (cfg : CFG) (s : Type) (pc slot : Nat) :=
  Lookup cfg s (Named cfg pc slot)

/-- Each frame carries the continuation and the rest of the stack. -/
private inductive Pending (cfg : CFG) (s : Type) (top : Value → Prop) : (Value → Prop) → Type where
  | root : Pending cfg s top top
  | caller {next here : Value → Prop} (resume : {v // next v} → ST s (Lookup cfg s here))
      (rest : Pending cfg s top here) : Pending cfg s top next

private inductive Origin (cfg : CFG) (goal : Value → Prop) where
  | known (name : {v // goal v})
  | earlier (pc i : Nat) (hint : EarlierName cfg i) (back : ∀ v, Named cfg pc i v → goal v)

private instance [h : Nonempty {v // goal v}] : Nonempty (Origin cfg goal) := by
  obtain ⟨v⟩ := h
  exact ⟨.known v⟩

@[inline] private def Renaming.source (r : Renaming s) (pc i : Nat) (hint : EarlierName r.cfg i)
    (back : ∀ v, Named r.cfg pc i v → goal v) : ST s (Origin r.cfg goal) := do
  if let some v ← r.find pc i then return .known ⟨v.val,back _ v.property⟩
  return .earlier pc i hint back

@[inline] private def Renaming.copy (r : Renaming s) (pc i : Nat)
    (back : ∀ v, Named r.cfg pc i v → goal v) : ST s (Origin r.cfg goal) := do
  if hold : r.cfg.fixedInputs[i]! then return .known ⟨.input i,back _ (.fixed hold)⟩
  r.source pc i .unknown back

/-- Walk unchanged edges in tail position. A copy or a join may need
    a separate lookup before the caller can finish this operand. -/
private partial def Renaming.origin (r : Renaming s) (chain : Current r.cfg) (slot : Nat)
    (near : EarlierName r.cfg slot) (edge : Edge) [Nonempty {v // goal v}]
    (back : ∀ {v}, Incoming r.cfg edge slot v → goal v) : ST s (Origin r.cfg goal) := do
  match edge with
  | .entry => return .known ⟨if r.cfg.entry[slot]! then .input slot else .vacant,back .entry⟩
  | .from prev exit =>
    match h : r.cfg.effects[prev]!.definition exit slot with
    | some (.value v) => return .known ⟨v,back (.write h)⟩
    | some (.copy src) =>
      r.copy prev src (fun _ v => back (.copied h v))
    | none =>
      -- An incoming operand can cross many unchanged edges. Only joins
      -- and actual IR uses need a binding in the persistent SSA table.
      let recent := fun (_ : Unit) =>
        match near with
        | .unknown => none
        | .saved k v => if same : k = prev then some (same ▸ v) else none
      match (← r.find prev slot).orElse recent with
      | some v => return .known ⟨v.val,back (.kept h v.property)⟩
      | none =>
        match hit : r.cfg.previous prev slot with
        | some (_, .value v) => return .known ⟨v,back (.kept h (.write hit))⟩
        | some (atPC, .copy src) =>
          r.copy atPC src (fun _ v => back (.kept h (.copied hit v)))
        | none =>
          let head := r.cfg.heads[prev]!
          match one : r.cfg.predecessors[head]! with
          | [_] =>
            let origin := chain.origin head slot one
            Renaming.origin r chain slot near origin.val (fun src => back (.kept h (.head hit (origin.property _ src))))
          | _ =>
            r.source head slot near (fun _ v => back (.kept h (.head hit v)))

@[inline] private def Origin.resolve (origin : Origin cfg goal)
    (next : {v // goal v} → ST s (Request cfg s pc slot)) : ST s (Request cfg s pc slot) :=
  match origin with
  | .known v => next v
  | .earlier k i near back => pure (.need k i near fun v => next ⟨v.val,back _ v.property⟩)

@[specialize] private def grouped {cfg : CFG} {slot : Nat} {s : Type}
    (read : (e : Edge) → ST s (Origin cfg (Incoming cfg e slot))) (todo : List Edge) (head : Edge)
    (es : List Edge) (held : Held cfg slot es head)
    (seen : List (Edge × Value)) (done : Sources cfg slot seen)
    {order : List Edge → Prop} (keys : order (todo.reverse ++ (head::es) ++ seen.map Prod.fst))
    (finish : Rows cfg slot order → ST s (Request cfg s pc slot)) : ST s (Request cfg s pc slot) :=
  match todo with
  | [] => do
    (← read head).resolve fun v =>
      let row := close head es v seen done held
      finish ⟨row.val,by simpa [row.property.1] using keys,row.property.2⟩
  | next :: rest => do
    if let some step := reuses? cfg slot head next then
      have prior : Held cfg slot (head::es) next := by
        intro v value
        have h := step.down v value
        simpa [or_imp,forall_and] using And.intro h (held v h)
      grouped read rest next (head::es) prior seen done (by simpa [List.reverse_cons,List.append_assoc] using keys) finish
    else
      (← read head).resolve fun v =>
        let row := close head es v seen done held
        grouped read rest next [] (by simp [Held]) row.val row.property.2 (by
          simpa [row.property.1,List.reverse_cons,List.append_assoc] using keys) finish

/-- A recursive lookup can have used a provisional parameter before
    this join resolves. Retain its substitution if any slot read it. -/
@[inline] private def Renaming.finish (r : Renaming s) (pc slot before : Nat) (provisional : Name r.cfg pc slot)
    (rows : Rows r.cfg slot (· = r.cfg.predecessors[pc]!.reverse))
    (result : Option Value) (agrees : (Value.param pc slot).commonBy? Prod.snd rows.val = result)
    (pack : EdgeOrder r.cfg pc → Parameter)
    (packed : ∀ p, pack p = Parameter.pack (.param pc slot) (rows.val.map Prod.fst) rows.val.length rows.val) :
    ST s (Request r.cfg s pc slot) := do
  let keep : ST s Unit := do
    let plan ← r.edgeOrder pc
    have ok : Supplied r.cfg (pack plan) := by
      rw [packed]
      exact .pack _ _ _ rows.property.1 rows.property.2
    r.parameters.modify (·.push (pack plan) ok)
  match result with
  | some v =>
    if before != (← r.parameterReads.get)[pc]! then keep
    return .done (← r.record pc slot ⟨v,.common _ rows.property.1 rows.property.2 agrees⟩)
  | none =>
    keep
    return .done provisional

/-- Install the parameter before following backedges. Two-way joins
    already have a shared edge order, so store only their values. -/
private def Renaming.join (r : Renaming s) (chain : Current r.cfg) (pc slot : Nat)
    (order : r.cfg.predecessors[pc]! = later :: prior :: rest) (known : EarlierName r.cfg slot) :
    ST s (Request r.cfg s pc slot) := do
  let read (e : Edge) hint := r.origin chain slot hint e (goal := Incoming r.cfg e slot) (fun h => h)
  let key := Value.param pc slot
  let provisional ← r.record pc slot ⟨key,.parameter⟩
  let before := (← r.parameterReads.get)[pc]!
  match shape : rest with
  | next :: tail =>
    grouped (order := (· = r.cfg.predecessors[pc]!.reverse)) (fun e => read e known)
      (prior::next::tail) later [] (by simp [Held]) [] (by simp [Sources]) (by simp [order,shape]) fun rows =>
      r.finish pc slot before provisional rows (key.commonBy? Prod.snd rows.val) rfl
        (fun p => Parameter.pack key p.val.1 p.val.2 rows.val) (by
          intro p
          have length : r.cfg.predecessors[pc]!.length = rows.val.length := by
            simpa using (congrArg List.length rows.property.1).symm
          simp only [p.property,←rows.property.1,length,key])
  | [] =>
    let pair (a : InputName r.cfg prior slot) (b : InputName r.cfg later slot) :=
      let rows : Rows r.cfg slot (· = r.cfg.predecessors[pc]!.reverse) :=
        ⟨[(prior,a.val),(later,b.val)],by simp [order,shape],by
          simpa [Sources,or_imp,forall_and] using And.intro a.property b.property⟩
      let result := key.commonPair? a.val b.val
      r.finish pc slot before provisional rows result (by simp [rows,Value.commonBy?,Value.commonPair?,result,key])
        (fun p => ⟨key,p.val.1,2,.vacant,{},[a.val,b.val]⟩) (by
          intro p
          simp [Parameter.pack,p.property,order,shape,rows,key])
    -- Resolve an earlier refusal before the cleanup that follows it.
    if prior matches .from _ .refusal then
      (← read prior known).resolve fun a => do
        (← read later (known.onRefusal prior a)).resolve fun b => pair a b
    else
      (← read later known).resolve fun b => do
        (← read prior known).resolve fun a => pair a b

/-- Intermediate names and actual IR uses share one lookup. Calls
    without a pending join can bind the result directly. -/
@[inline] private def Renaming.locate (r : Renaming s) (chain : Current r.cfg) (pc slot : Nat)
    (known : EarlierName r.cfg slot) (bind : Origin r.cfg (Named r.cfg pc slot) → ST s α)
    (finish : Request r.cfg s pc slot → ST s α) : ST s α := do
  let head := r.cfg.heads[pc]!
  match hit : r.cfg.previous pc slot with
  | some (_, .value v) => bind (.known ⟨v,.write hit⟩)
  | some (atPC, .copy src) => bind (← r.copy atPC src (fun _ h => Named.copied hit h))
  | none =>
    if head != pc then return ← bind (← r.source head slot known (fun _ h => Named.head hit h))
    match order : r.cfg.predecessors[pc]! with
    | [] => bind (.known ⟨.vacant,.orphan order⟩)
    | [_] =>
      let source := chain.origin pc slot order
      bind (← r.origin chain slot known source.val (fun src => source.property _ src))
    | a::b::_ =>
      if let some prior ← r.earlier? chain pc slot a b then
        return ← bind (← r.source prior.val slot known prior.property)
      finish (← r.join chain pc slot order known)

private def Renaming.query (r : Renaming s) (chain : Current r.cfg) (pc slot : Nat)
    (known : EarlierName r.cfg slot) : ST s (Request r.cfg s pc slot) :=
  r.locate chain pc slot known (fun src => src.resolve fun v => do
    return .done (← r.record pc slot v)) pure

/-- Keep pending reads on an explicit stack. Each caller still sees
    names and provisional parameters in depth-first predecessor order. -/
private partial def Renaming.resume (r : Renaming s) (chain : Current r.cfg)
    (pending : Pending r.cfg s (Named r.cfg pc slot) goal) (req : Lookup r.cfg s goal) :
    ST s (Name r.cfg pc slot) :=
  match req with
  | .done v =>
    match pending with
    | .root => pure v
    | .caller next rest => do Renaming.resume r chain rest (← next v)
  | .need site home near next => do
    match ← r.query chain site home near with
    | .done v => Renaming.resume r chain pending (← (show ST s _ from next v))
    | child => Renaming.resume r chain (.caller next pending) child

private def Renaming.read (r : Renaming s) (chain : Current r.cfg) (pc slot : Nat) : ST s (Name r.cfg pc slot) := do
  -- No join is open at the start of an actual IR read.
  if let some v := (← r.values.get).find pc slot then return v
  let bind : Origin r.cfg (Named r.cfg pc slot) → ST s (Name r.cfg pc slot)
    | .known v => r.record pc slot v
    | .earlier k i near back => do
      let v ← r.resume chain .root (← r.query chain k i near)
      r.record pc slot ⟨v.val,back _ v.property⟩
  r.locate chain pc slot .unknown bind (r.resume chain .root)

def nameValues (cfg : CFG) (size : Nat) : Renamed cfg × Parameter.Batch := runST fun s => do
  let effects := cfg.effects
  let names : Renaming s := ⟨cfg, ← ST.mkRef {}, ← ST.mkRef (Stored.empty size), ← ST.mkRef Parameters.empty,
    ← ST.mkRef (Array.replicate size 0), ← ST.mkRef {},
    Thunk.mk fun _ => Cleanup.index cfg, Thunk.mk fun _ => siblingSites cfg⟩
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
      if i != other && !cfg.fixedInputs[other]! then discard <| names.read chain pc other
  let allParams ← names.parameters.get
  let a := if allParams.val.size == parameters.val.size then first else allParams.simplify
  let raw ← names.values.get
  let values := raw.rename a
  let ps := allParams.batch
  let params := if a.table.isEmpty then ps else ps.rename a.table.contains a.table.resolveParameter
  return (values,params)

end Vive.Core.SSA.Builder
