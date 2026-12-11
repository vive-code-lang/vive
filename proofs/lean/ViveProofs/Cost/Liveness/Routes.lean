-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Liveness.Release

/-! Decode the exact instruction sequence on an elaborated edge. A
    nonempty release appends one group end followed by storage descriptor
    returns. Execution follows the appended sites in reverse order. -/
namespace ViveProofs.Cost.Liveness.Release

open Vive.Core Check.LoanLiveness

abbrev Lookup := Nat → Instr → Prop

def fetch (code : Array Instr) (pc : Nat) (ins : Instr) := code[pc]? = some ins

/-- Follow synthetic instructions back to the original target. Each
    step is fresh, has identical exits and moves to a smaller PC. -/
inductive Route (read : Lookup) (base dst : Nat) : Nat → List Op → Prop where
  | stop : Route read base dst dst []
  | next (added : base ≤ pc) (down : k < pc) (ins : read pc (.step op k k)) (tail : Route read base dst k ops) :
      Route read base dst pc (op::ops)

theorem Route.keep {read more : Lookup} (h : Route read base dst pc ops)
    (all : ∀ i, base ≤ i → ∀ ins, read i ins → more i ins) : Route more base dst pc ops := by
  induction h with
  | stop => exact .stop
  | next fresh down hit _ ih => exact .next fresh down (all _ fresh _ hit) ih

theorem Route.length {read : Lookup} (h : Route read base dst pc ops) : dst + ops.length ≤ pc := by
  induction h <;> simp only [List.length_cons,List.length_nil] <;> omega

def returnOp? (p : Plan) (i : Nat) : Option Op :=
  p.lenders[i]?.map fun root => restore i root p.slots[i]!.ty

def returns (p : Plan) (loans : List Nat) :=
  if p.lenders.isEmpty then [] else (loans.filterMap (returnOp? p)).reverse

def sequence (p : Plan) (pc dst : Nat) (e : Edge) :=
  if ends p pc dst e == 0 then [] else
    let loans := releases p pc dst e
    returns p loans ++ [.endLoans loans]

theorem sequence_bound (p : Plan) (pc dst e) : (sequence p pc dst e).length ≤ (releases p pc dst e).length+1 := by
  have bound := List.length_filterMap_le (returnOp? p) (releases p pc dst e)
  unfold sequence returns
  split <;> simp
  split <;> simp [bound]

private structure Appends (a b : Array Instr) : Prop where
  grows : a.size ≤ b.size
  keep : ∀ i ins, fetch a i ins → fetch b i ins

private theorem Appends.refl (a : Array Instr) : Appends a a := ⟨Nat.le_refl _,fun _ _ => id⟩

private theorem Appends.push (a : Array Instr) (ins : Instr) : Appends a (a.push ins) := by
  refine ⟨by simp,fun i x hit => ?_⟩
  have hi := (Array.getElem?_eq_some_iff.mp hit).1
  simp only [fetch,Array.getElem?_push,if_neg (Nat.ne_of_lt hi)]
  exact hit

private theorem Appends.trans (h : Appends a b) (g : Appends b c) : Appends a c :=
  ⟨Nat.le_trans h.grows g.grows,fun i x e => g.keep i x (h.keep i x e)⟩

private abbrev Tail := Nat × Array Instr × Array Line

private structure Segment (base : Nat) (src : Array Instr) (dst : Nat) (out : Tail) (ops : List Op) : Prop where
  fresh : base ≤ out.2.1.size
  inRange : out.1 < out.2.1.size
  appended : Appends src out.2.1
  route : Route (fetch out.2.1) base dst out.1 ops

private theorem Segment.start (fresh : n ≤ src.size) (here : dst < src.size) :
    Segment n src dst (dst,src,ls) [] := ⟨fresh,here,Appends.refl _,.stop⟩

private theorem Segment.push {out : Tail} (h : Segment n src dst out ops) (op : Op) (line : Line) :
    let ins : Instr := .step op out.1 out.1
    Segment n src dst (out.2.1.size,out.2.1.push ins,out.2.2.push line) (op::ops) := by
  have new := Appends.push out.2.1 (.step op out.1 out.1)
  exact ⟨Nat.le_trans h.fresh new.grows,by simp,h.appended.trans new,
    .next h.fresh h.inRange (by simp [fetch]) (h.route.keep (fun i _ => new.keep i))⟩

private theorem collect {pick : Nat → Option Op} {f : Tail → Nat → Tail} (loans : List Nat)
    (h : Segment n src dst out ops)
    (move : ∀ tail ops i, Segment n src dst tail ops → Segment n src dst (f tail i) ((pick i).toList ++ ops)) :
    Segment n src dst (loans.foldl f out) ((loans.filterMap pick).reverse ++ ops) := by
  induction loans generalizing out ops with
  | nil => exact h
  | cons i xs ih =>
    have step := ih (move _ _ i h)
    cases choose : pick i <;> simpa [choose] using step

private theorem edge (p : Plan) (fresh : n ≤ src.size) (here : dst < src.size) :
    Segment n src dst (p.edge d pc dst e src lines) (sequence p pc dst e) := by
  have initial := Segment.start (ls := lines) fresh here
  unfold Plan.edge
  dsimp only
  split
  · rename_i skip
    change (ends p pc dst e == 0) = true at skip
    simpa only [sequence,skip,if_true] using initial
  rename_i yes
  change ¬(ends p pc dst e == 0) = true at yes
  simp only [sequence,if_neg yes,returns]
  rw [Vive.BitMask.indices_inter]
  split
  · rename_i empty
    simp only [empty,if_true,List.nil_append]
    exact initial.push _ _
  · apply collect _ (initial.push _ _)
    rintro ⟨k,body,ls⟩ ops i h
    dsimp only
    cases eq : p.lenders[i]? <;> simp only [returnOp?,eq]
    · exact h
    · exact h.push _ _

/-- The new edge executes precisely the prescribed sequence. -/
theorem edge_route (p : Plan) (here : dst < src.size) :
    let result := p.edge d pc dst e src lines
    Route (fetch result.2.1) src.size dst result.1 (sequence p pc dst e) :=
  (edge p (Nat.le_refl _) here).route

structure Target where
  dst : Nat
  ops : List Op

def success (p : Plan) (pc dst : Nat) : Target := ⟨dst,sequence p pc dst p.info[pc]!.yes⟩

/-- With a dormant refusal, the first worker of a pair keeps its
    alternate target. Other operations share the success route. -/
def refusal (p : Plan) (pc : Nat) (op : Op) (yes no : Nat) : Target :=
  if p.canRefuse op then ⟨no,sequence p pc no p.info[pc]!.no⟩ else
    if yes != no && p.first.contains pc then ⟨no,[]⟩ else success p pc yes

def Target.routed (t : Target) (read : Lookup) (base start : Nat) := Route read base t.dst start t.ops

def Redirected (p : Plan) (read : Lookup) (base pc : Nat) : Instr → Prop
  | .step op yes no => ∃ a b, read pc (.step op a b) ∧
      (success p pc yes).routed read base a ∧ (refusal p pc op yes no).routed read base b
  | ins => read pc ins

theorem Redirected.keep {read more : Lookup} (h : Redirected p read base pc ins)
    (self : ∀ ins, read pc ins → more pc ins) (rest : ∀ i, base ≤ i → ∀ ins, read i ins → more i ins) :
    Redirected p more base pc ins := by
  cases ins <;> try exact self _ h
  obtain ⟨a,b,at_,yes,no⟩ := h
  exact ⟨a,b,self _ at_,Route.keep yes rest,Route.keep no rest⟩

private theorem fetch_same (code : Array Instr) (pc : Nat) (op : Instr) (diff : i ≠ pc) :
    fetch code i ins → fetch (code.set! pc op) i ins := by
  simp [fetch,Array.set!,Array.getElem?_setIfInBounds,Ne.symm diff]

private structure Changes (p : Plan) (n pc : Nat) (ins : Instr) (before after : Array Instr) : Prop where
  size : n ≤ after.size
  other : ∀ i, i ≠ pc → ∀ op, fetch before i op → fetch after i op
  now : fetch before pc ins ∨ Redirected p (fetch before) n pc ins → Redirected p (fetch after) n pc ins

private theorem inserted (p : Plan) (valid : pc < n) (fits : ControlFlow.Within n ins) (room : n ≤ src.size) :
    Changes p n pc ins src (p.insert d pc ins src lines).1 := by
  cases ins with
  | jump | ret | fault => exact ⟨room,fun _ _ _ => id,fun h => h.elim id id⟩
  | step op yes no =>
    let u := p.info[pc]!
    let first := p.edge d pc yes u.yes src lines
    let last := if p.canRefuse op then p.edge d pc no u.no first.2.1 first.2.2
      else if yes != no && p.first.contains pc then (no,first.2) else first
    let target := refusal p pc op yes no
    have pre : Segment n src yes first (success p pc yes).ops := edge p room (Nat.lt_of_lt_of_le fits.1 room)
    have next : Segment n first.2.1 target.dst last target.ops := by
      unfold last target refusal
      split
      · exact edge p pre.fresh (Nat.lt_of_lt_of_le fits.2 pre.fresh)
      split
      · exact Segment.start pre.fresh (Nat.lt_of_lt_of_le fits.2 pre.fresh)
      · exact ⟨pre.fresh,pre.inRange,Appends.refl _,pre.route⟩
    let body := last.2.1
    let step : Instr := .step op first.1 last.1
    let out := body.set! pc step
    have inside : pc < body.size := Nat.lt_of_lt_of_le valid next.fresh
    have moved : fetch out pc step := by simp [fetch,out,Array.set!,inside]
    have more (i) (hi : n ≤ i) (ins) (hit : fetch body i ins) : fetch out i ins :=
      fetch_same _ _ _ (by omega) hit
    have head := pre.route.keep (fun i hi x e => more i hi x (next.appended.keep i x e))
    have tail := next.route.keep more
    have prior := pre.appended.trans next.appended
    change Changes p n pc _ src out
    exact ⟨by simpa [out] using next.fresh,
      fun i hi x e => fetch_same _ _ _ hi (prior.keep i x e),fun _ => ⟨_,_,moved,head,tail⟩⟩

private abbrev State := MProd (Array Line) (Array Instr)

private def putAt (p : Plan) (d : Proc) (code : Array Instr) (s : State) (pc : Nat) : State :=
  let (ops,ls) := p.insert d pc code[pc]! s.2 s.1
  ⟨ls,ops⟩

private theorem planned_eq (p : Plan) (d : Proc) (code : Array Instr) :
    (p.apply d code).2 = ((List.range code.size).foldl (putAt p d code) ⟨d.body,code⟩).2 := by
  simp only [Plan.apply,Std.Range.forIn'_eq_forIn'_range',
    Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,Id.run,pure_bind]
  rw [Joins.fold (g := putAt p d code)]
  · rw [List.range_eq_range']; rfl
  intro i hi s
  unfold putAt
  rw [getElem!_pos code i (by simpa using hi)]

private theorem finished (p : Plan) (d : Proc) (valid : ControlFlow.Graph code)
    (pcs : List Nat) (s : State) (fits : ∀ i ∈ pcs, i < code.size) (large : code.size ≤ s.2.size)
    (prior : (pc ∈ pcs ∧ fetch s.2 pc code[pc]!) ∨ Redirected p (fetch s.2) code.size pc code[pc]!) :
    Redirected p (fetch (pcs.foldl (putAt p d code) s).2) code.size pc code[pc]! := by
  induction pcs generalizing s with
  | nil => exact prior.resolve_left (by simp)
  | cons i xs ih =>
    obtain ⟨inside,rest⟩ := List.forall_mem_cons.mp fits
    let t := putAt p d code s i
    have action : Changes p code.size i code[i]! s.2 t.2 := inserted p inside (valid.get _ inside) large
    apply ih t rest action.size
    by_cases eq : pc = i
    · subst pc
      exact .inr (action.now (prior.imp_left And.right))
    rcases prior with ⟨mem,hit⟩|completed
    · exact .inl ⟨(List.mem_cons.mp mem).resolve_left eq,action.other pc eq _ hit⟩
    exact .inr (completed.keep (action.other pc eq) (fun j hj => action.other j (by omega)))

/-- All original instructions are still at their original PCs. For
    steps the two edge fields select routes through the exact release
    sequences. Each route consists of decreasing fresh PCs followed
    by the original target selected by the refusal policy. -/
theorem routed (p : Plan) (d : Proc) (valid : ControlFlow.Graph code) (pc_ : pc < code.size) :
    Redirected p (fetch (p.apply d code).2) code.size pc code[pc]! := by
  rw [planned_eq]
  apply finished p d valid _ _ (by simp) (Nat.le_refl _)
  exact .inl ⟨List.mem_range.mpr pc_,by simp [fetch,pc_,getElem!_pos code pc pc_]⟩

def Discharged (a : Input) (dst : Nat) : Op → Prop
  | .endLoans loans => Safe a dst loans ∧ loans ≠ []
  | .returnOctets i _ _ | .object (.restore _ i ..) => i < a.width ∧ eligible a.decl a.slots i ∧ ¬Needed a.problem dst i
  | _ => False

theorem Guarded.discharged (guard : Guarded a p) (ok : dst < a.code.size) :
    ∀ op ∈ sequence p pc dst e, Discharged a dst op := by
  intro op h
  by_cases zero : ends p pc dst e = 0
  · simp [sequence,zero] at h
  simp only [sequence,beq_iff_eq,if_neg zero,List.mem_append,List.mem_singleton] at h
  have safe := guard.safe (pc := pc) (e := e) ok
  rcases h with oct | rfl
  · unfold returns at oct
    split at oct <;> try contradiction
    obtain ⟨i,mem,eq⟩ := List.mem_filterMap.mp (List.mem_reverse.mp oct)
    obtain ⟨root,_,rfl⟩ := Option.map_eq_some'.mp eq
    unfold restore
    split <;> exact ⟨(safe.eligible i mem).1,(safe.eligible i mem).2,safe.discharged i mem⟩
  exact ⟨safe,guard.nonempty zero⟩

def Target.safe (a : Input) (t : Target) :=
  t.dst < a.code.size ∧ t.ops.length ≤ a.width+1 ∧ ∀ op ∈ t.ops, Discharged a t.dst op

private theorem Guarded.route_safe (guard : Guarded a p) (ok : dst < a.code.size) :
    Target.safe a ⟨dst,sequence p pc dst e⟩ := by
  have total : p.locals.length ≤ a.width := by
    rw [guard.locals,locals_eq]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp [Input.width])
  have sub : (releases p pc dst e).length ≤ a.width := Nat.le_trans (List.length_filter_le _ _) total
  exact ⟨ok,Nat.le_trans (sequence_bound ..) (Nat.succ_le_succ sub),guard.discharged ok⟩

theorem Guarded.both_safe (guard : Guarded a p) (fits : ControlFlow.Within a.code.size (.step op yes no)) :
    (success p pc yes).safe a ∧ (refusal p pc op yes no).safe a := by
  refine ⟨guard.route_safe fits.1,?_⟩
  unfold refusal
  split
  · exact guard.route_safe fits.2
  split
  · exact ⟨fits.2,by simp,by simp⟩
  exact guard.route_safe fits.1

end ViveProofs.Cost.Liveness.Release
