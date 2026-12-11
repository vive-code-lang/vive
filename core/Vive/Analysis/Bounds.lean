-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Basic
import Vive.Analysis.Bounds.Graph
import Vive.Analysis.Flow

/-! Solve access and extent facts on the checked scheduler graph.
`Bounds.Primitive` describes individual heap operations and `Bounds.Graph`
relates checked system and call steps to their outgoing edges. -/
namespace Vive.Analysis.Bounds

open Language System

/-- A comparison against the capacity, or against a smaller literal, is sufficient. -/
def coversLimit (capacity limit : Arg) : Bool :=
  match capacity, limit with
  | .lit c, .lit l => decide (l.toNat ≤ c.toNat)
  | _, _ => decide (capacity = limit)

theorem coversLimit_values {capacity limit : Arg} (covers : coversLimit capacity limit = true)
    (capValue : capacity.eval x = some c) (limValue : limit.eval x = some l) :
    l.toNat ≤ c.toNat := by
  cases capacity <;> cases limit <;> simp [coversLimit] at covers
  case lit.lit =>
    cases Option.some.inj capValue
    cases Option.some.inj limValue
    exact covers
  case reg.reg =>
    subst_vars
    cases Option.some.inj (capValue.symm.trans limValue)
    exact Nat.le_refl _

theorem true_lt (step : exec (.test .lt i limit) x env = some (true, y)) :
    y = x ∧ ∃ vi vl, i.eval x = some vi ∧ limit.eval x = some vl ∧ vi.toNat < vl.toNat := by
  obtain ⟨rfl, vi, vl, index, bound, lt⟩ := test_effect step
  exact ⟨rfl, vi, vl, index, bound, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true lt)⟩

theorem set_literal (step : exec (.set dst (.lit v)) x env = some (true, y)) :
    (Vive.Core.IR.Arg.reg dst).eval y = some v := by
  cases hit : x[dst]? with
  | none => simp [exec, hit] at step
  | some row =>
    simp [exec, Vive.Core.IR.Arg.eval, hit] at step
    cases step
    simp [Vive.Core.IR.Arg.eval, getWord?, putWord, List.getElem?_modify, hit]

theorem inBounds_lt (lower : AtLeast x s capacity)
    (index : i.eval x = some vi) (limitValue : limit.eval x = some vl)
    (lt : vi.toNat < vl.toNat) (covers : coversLimit capacity limit = true) : InBounds x s i := by
  obtain ⟨c, n, capValue, extent, enough⟩ := lower
  have fits := coversLimit_values covers capValue limitValue
  obtain ⟨row, e, cells, hit, owner, size⟩ := extent
  exact ⟨row, e, cells, vi, hit, owner, index, by omega⟩

theorem inBounds_value (lower : AtLeast x s (.lit cap)) (index : i.eval x = some v)
    (lt : v.toNat < cap.toNat) : InBounds x s i :=
  inBounds_lt lower index (limit := .lit cap) rfl lt (by simp [coversLimit])

/-- Only identical facts on every incoming edge survive a CFG join. -/
def join (a b : Facts) : Facts := a.filter (b.contains ·)

theorem join_left (valid : Holds a x) : Holds (join a b) x :=
  fun f member => valid f (List.mem_filter.mp member).1

theorem join_right (valid : Holds b x) : Holds (join a b) x :=
  fun f member => valid f (List.contains_iff_mem.mp (List.mem_filter.mp member).2)

private def Fact.extent : Fact → Option (Nat × Arg)
  | .length s n => some (s,.lit n)
  | .floor s a => some (s,a)
  | .access .. => none

private theorem extent_sound {f : Fact} (h : f.holds x) (extent : f.extent = some (s,a)) : AtLeast x s a := by
  cases f <;> cases extent
  · exact ⟨_,_,rfl,h,Nat.le_refl _⟩
  · exact h

private def exceeds (v : Word) : Arg → Bool
  | .lit cap => decide (v.toNat < cap.toNat)
  | .reg _ => false

private def implies (slot : Nat) (index : Arg) (last : Nat) : Fact → Bool
  | .access s i endAt => decide (s = slot ∧ i = index ∧ last ≤ endAt)
  | .length s n | .floor s (.lit n) => match index with
    | .lit i => decide (s = slot ∧ i.toNat + last < n.toNat)
    | .reg _ => false
  | .floor _ (.reg _) => false

def proves (facts : Facts) (slot : Nat) (index : Arg) (last : Nat := 0) :=
  facts.any (implies slot index last)

theorem proves_inBounds (admitted : proves facts s i last = true) (valid : Holds facts x) : InBounds x s i last := by
  obtain ⟨f, hf, hit⟩ := List.any_eq_true.mp admitted
  have holds := valid f hf
  cases f with
  | access slot idx stop =>
    obtain ⟨rfl,rfl,le⟩ := of_decide_eq_true hit
    obtain ⟨row,e,c,v,found,owner,value,bound⟩ := holds
    exact ⟨row,e,c,v,found,owner,value,Nat.lt_of_le_of_lt (Nat.add_le_add_left le _) bound⟩
  | length slot len =>
    cases i with
    | reg => contradiction
    | lit w =>
      obtain ⟨rfl,bound⟩ := of_decide_eq_true hit
      obtain ⟨row,e,c,found,owner,size⟩ := holds
      exact ⟨row,e,c,w,found,owner,rfl,size ▸ bound⟩
  | floor slot cap =>
    cases cap <;> cases i <;> try contradiction
    obtain ⟨rfl,bound⟩ := of_decide_eq_true hit
    obtain ⟨v,n,hv,⟨row,e,c,found,owner,size⟩,floor⟩ := holds
    cases hv
    exact ⟨row,e,c,_,found,owner,rfl,by omega⟩

private def depends (f : Fact) (dst : Nat) : Bool :=
  match f with
  | .access s (.reg i) _ | .floor s (.reg i) => s == dst || i == dst
  | .access s _ _ | .length s _ | .floor s _ => s == dst

private def forget (dst : Nat) (facts : Facts) := facts.filter (!depends · dst)

private def Fact.retained (writes : List Nat) : Fact → Bool
  | .length s _ => !writes.contains s
  | .access s i _ | .floor s i => !writes.contains s && CallEffects.keeps writes i

private theorem retained_sound (valid : Holds facts x) (frame : CallEffects.Preserves writes x y) :
    Holds (facts.filter (Fact.retained writes)) y := by
  intro f member
  obtain ⟨found,retained⟩ := List.mem_filter.mp member
  have holds := valid f found
  cases f with
  | length s n =>
    have same : s ∉ writes := by simpa [Fact.retained, List.contains_iff_mem] using retained
    simpa only [Fact.holds, LengthIs, frame.row s same] using holds
  | access s i last | floor s i =>
    obtain ⟨owner,index⟩ := Bool.and_eq_true_iff.mp retained
    have same : s ∉ writes := by simpa [List.contains_iff_mem] using owner
    simpa only [Fact.holds, InBounds, AtLeast, LengthIs, frame.row s same, frame.arg index] using holds

private theorem forget_sound (valid : Holds facts x)
    (unchanged : ∀ j, j ≠ dst → y[j]? = x[j]?) : Holds (forget dst facts) y := by
  intro f member
  obtain ⟨mem, keep⟩ := List.mem_filter.mp member
  have holds := valid f mem
  cases f with
  | length s n =>
    have other : s ≠ dst := by simpa [depends] using keep
    obtain ⟨row,e,cells,hit,owner,size⟩ := holds
    exact ⟨row,e,cells,(unchanged _ other).trans hit,owner,size⟩
  | access s idx last =>
    obtain ⟨row,e,cells,v,hit,owner,value,bound⟩ := holds
    have other : s ≠ dst := by
      intro same; subst s; cases idx <;> simp [depends] at keep
    refine ⟨row,e,cells,v,(unchanged _ other).trans hit,owner,?_,bound⟩
    cases idx with
    | lit => exact value
    | reg i =>
      have separate : i ≠ dst := by simpa [depends, other] using keep
      simpa [Vive.Core.IR.Arg.eval, getWord?, unchanged _ separate] using value

  | floor s a =>
    have other : s ≠ dst := by intro same; subst s; cases a <;> simp [depends] at keep
    have argOther : a ≠ .reg dst := by intro same; rw [same] at keep; simp [depends] at keep
    obtain ⟨v,n,value,⟨r,e,c,hit,owner,size⟩,le⟩ := holds
    exact ⟨v,n,(eval_other argOther unchanged).trans value,
      ⟨r,e,c,(unchanged _ other).trans hit,owner,size⟩,le⟩

private theorem insert_sound (valid : Holds facts x) (new : f.holds x) : Holds (facts.insert f) x :=
  fun g hg => (List.mem_insert_iff.mp hg).elim (fun eq => eq ▸ new) (valid g)

/-- Spending a fact on every literal within a known extent would push the
extent itself out of the bounded fact set. -/
private def recordAccess (facts : Facts) (s : Nat) (i : Arg) : Facts :=
  if proves facts s i then facts else .access s i :: facts

private theorem record_sound (valid : Holds facts x) (safe : InBounds x s i) :
    Holds (recordAccess facts s i) x := by
  unfold recordAccess
  split
  · exact valid
  · intro f hf; cases List.mem_cons.mp hf with
    | inl same => exact same ▸ safe
    | inr old => exact valid f old

/-- A load supplies a fact about the input registers. Forget the destination
after adding it, including when the load replaces its own index. -/
private def afterRead (op : Op) (facts : Facts) : Facts :=
  match op with
  | .load _ s i => recordAccess facts s i
  | _ => facts

private theorem afterRead_sound (valid : Holds facts x) (step : exec op x env = some (true, y)) :
    Holds (afterRead op facts) x := by
  cases op <;> first | exact valid | exact record_sound valid (load_success_bound step)

/-- Only the success edge of allocation establishes extent. The failed
allocation keeps the previous state. -/
private def afterAlloc (op : Op) (facts : Facts) : Facts :=
  match op with
  | .allocate s (.lit n) => facts.insert (.length s n)
  | .allocate s (.reg i) => if i == s then facts else facts.insert (.floor s (.reg i))
  | _ => facts

private theorem afterAlloc_sound (valid : Holds facts y) (step : exec op x env = some (true, y)) :
    Holds (afterAlloc op facts) y := by
  cases op <;> try exact valid
  case allocate _ length =>
    cases length with
    | lit => exact insert_sound valid (allocate_success_length step)
    | reg i => simp only [afterAlloc]; split
               · exact valid
               · exact insert_sound valid (alloc_lower (by simp_all) step)

/-- Read and write effects apply to individual outgoing edges. Any other
operation is a barrier until its effect on slots has been established. -/
private def basicTransfer (op : Op) (facts : Facts) (ok : Bool) : Facts :=
  match writeSlot? op with
  | some dst =>
    if ok then afterAlloc op (forget dst (afterRead op facts)) else facts
  | none => match op with
    | .test .. => facts
    | .store s i _ => if ok then recordAccess facts s i else facts
    | _ => []

private theorem basicTransfer_sound (valid : Holds facts x) (step : exec op x env = some (b,y)) :
    Holds (basicTransfer op facts b) y := by
  unfold basicTransfer
  cases written : writeSlot? op with
  | some dst =>
    have effect := write_slot_effect written step
    cases b with
    | false => exact effect.2 rfl ▸ valid
    | true => exact afterAlloc_sound (forget_sound (afterRead_sound valid step) effect.1) step
  | none =>
    have none : Holds [] y := fun _ h => by cases h
    cases op <;> try exact none
    case test => exact (test_effect step).1 ▸ valid
    case store s i value =>
      have kept := store_keeps_facts step
      have old : Holds facts y := by
        intro f member
        cases f with
        | length slot n => exact kept.2.1 (valid (.length slot n) member)
        | floor slot a =>
          obtain ⟨v,n,value,extent,le⟩ := valid (.floor slot a) member
          exact ⟨v,n,(kept.2.2 a).trans value,kept.2.1 extent,le⟩
        | access slot j last => exact kept.1 (valid (.access slot j last) member)
      cases b with
      | true => exact record_sound old (store_success_next_bound step)
      | false => exact old

/-- Generate the same access fact from either a literal index assignment or
a strict comparison against a known allocation extent. Intersection then
retains that fact when both the loop entry and backedge establish it. -/
private def promote (used : Nat → Arg → Bool) (facts : Facts) (i : Arg) (accepts : Arg → Bool) : Facts :=
  facts.foldl (fun out f => match f.extent with
    | some (s,a) => if used s i && accepts a then recordAccess out s i else out
    | none => out) facts

private theorem promote_sound (valid : Holds facts x)
    (admit : ∀ {s a}, AtLeast x s a → accepts a = true → InBounds x s i) :
    Holds (promote used facts i accepts) x := by
  let step (out : Facts) (f : Fact) := match f.extent with
    | some (s,a) => if used s i && accepts a then recordAccess out s i else out
    | none => out
  have one : ∀ f, f.holds x → ∀ out, Holds out x → Holds (step out f) x := by
    intro f h out ok
    unfold step
    cases bound : f.extent with
    | none => exact ok
    | some pair =>
      obtain ⟨s,a⟩ := pair
      change Holds (if used s i && accepts a then recordAccess out s i else out) x
      split
      · exact record_sound ok (admit (extent_sound h bound) (Bool.and_eq_true_iff.mp (by assumption)).2)
      · exact ok
  have all : ∀ fs out, Holds fs x → Holds out x → Holds (fs.foldl step out) x := by
    intro fs
    induction fs with
    | nil => exact fun _ _ h => h
    | cons f fs ih =>
      intro out good keep
      exact ih _ (fun g hg => good _ (List.mem_cons_of_mem _ hg))
        (one f (good f (by simp)) out keep)
  exact all facts facts valid valid

private def weakenLength (slot : Nat) : Fact → Fact
  | .length s n => if s == slot then .floor s (.lit n) else .length s n
  | f => f

private theorem grow_sound (valid : Holds facts x)
    (step : exec (.grow dst a) x env = some (true,y)) :
    Holds ((facts.map (weakenLength dst)).insert (.floor dst a)) y := by
  apply insert_sound (f := .floor dst a) _ (grow_lower step)
  intro f member
  obtain ⟨old,mem,rfl⟩ := List.mem_map.mp member
  have h := valid old mem
  have kept := grow_keeps_bounds step
  cases old with
  | access s i last => exact kept.1 h
  | floor s bound => exact kept.2 h
  | length s n =>
    by_cases same : s = dst
    · subst s; simp [weakenLength]
      exact kept.2 ⟨n,n.toNat,rfl,h,Nat.le_refl _⟩
    · simp [weakenLength, same]
      obtain ⟨r,e,c,hit,owner,size⟩ := h
      have effects := write_slot_effect (by rfl : writeSlot? (.grow dst a) = some dst) step
      exact ⟨r,e,c,(effects.1 s same).trans hit,owner,size⟩

def transferOp (op : Op) (facts : Facts) (ok : Bool) (used : Nat → Arg → Bool) : Facts :=
  let base := basicTransfer op facts ok
  if ok then match op with
    | .test .lt i limit => promote used base i (coversLimit · limit)
    | .set dst (.lit v) => promote used base (.reg dst) (exceeds v)
    | .grow s a => (facts.map (weakenLength s)).insert (.floor s a)
    | _ => base
  else base

theorem transferOp_sound (valid : Holds facts x) (step : exec op x env = some (b,y)) :
    Holds (transferOp op facts b used) y := by
  have base := basicTransfer_sound valid step
  cases b with
  | false => exact base
  | true =>
    cases op <;> try exact base
    case set dst value =>
      cases value with
      | reg => exact base
      | lit v =>
        apply promote_sound base
        intro s cap lower fits
        cases cap with
        | reg => contradiction
        | lit bound => exact inBounds_value lower (set_literal step) (of_decide_eq_true fits)
    case test c i limit =>
      cases c <;> try exact base
      obtain ⟨rfl,vi,vl,hv,hl,lt⟩ := true_lt step
      exact promote_sound base fun lower covers => inBounds_lt lower hv hl lt covers
    case grow => exact grow_sound valid step

private def Effect.transfer (used : Nat → Arg → Bool) : Effect → Facts → Facts
  | .unchanged, f => f
  | .system op b, f => transferOp op f b used
  | .frame writes observed, f =>
    let kept := f.filter (Fact.retained writes)
    observed.elim kept (kept.insert ·)
  | .unknown, _ => []

private theorem Effect.sound (effect : Effect) (valid : Holds facts x) (taken : effect.permits x y) :
    Holds (effect.transfer used facts) y := by
  cases effect with
  | unchanged => exact taken ▸ valid
  | system op b => obtain ⟨env,step⟩ := taken; exact transferOp_sound valid step
  | frame writes observed =>
    have kept := retained_sound valid taken.1
    cases observed with
    | none => exact kept
    | some f => exact insert_sound kept (taken.2 f rfl)
  | unknown => exact fun _ member => by cases member

/-- Only promote facts for accesses that can consume them in this procedure. -/
private def accesses (graph : Graph) : _root_.Std.HashSet (Nat × Arg) := Id.run do
  let mut seen : _root_.Std.HashSet (Nat × Arg) := {}
  for edges in graph do
    for (_, effect) in edges do
      match effect with
      | .system (.load _ s i) true | .system (.store s i _) true
      | .frame _ (some (.access s i _)) => seen := seen.insert (s,i)
      | _ => pure ()
  return seen

def solve (graph : Graph) (entry : Facts) :=
  let seen := accesses graph
  let used := fun s i => seen.contains (s,i)
  forward graph.size entry join (FlowGraph.transfer graph fun _ effect facts =>
    (effect.transfer used facts).take factLimit)

/-- Every reachable guard admitted by the fixed point is in bounds, including
on every trip around a loop and after every possible call result. -/
theorem inBounds_on_visit {graph : Graph} (solved : solve graph entry = some a)
    (initialOK : Holds entry startState) (trace : Visit (Step graph) startState pc x)
    (atBlock : (a[pc]?).join = some facts) (admitted : proves facts s i last = true) :
    InBounds x s i last := by
  obtain ⟨found, atPC, valid⟩ := FlowGraph.onVisit solved initialOK join_right
    (fun valid taken f h => Effect.sound _ valid taken f (List.mem_of_mem_take h)) trace
  obtain rfl := Option.some.inj (atPC.symm.trans atBlock)
  exact proves_inBounds admitted valid

/-- True at exactly the labels where this analysis proves the access guard
redundant. A missing solution retains every guard in the procedure. -/
def analyze (f : Proc Standard.Ctx Standard.Op Standard.Cut) : Array Bool :=
  match solve (graph f) [] with
  | none => Array.replicate f.blocks.length false
  | some solution => f.blocks.toArray.mapIdx fun pc block =>
    (solution[pc]?).join.any fun facts => (access block.2).any fun (s, i) => proves facts s i

/-- The decision consumed by the native renderer implies the concrete bound
on every modeled visit to this exact instruction. -/
theorem analyze_sound {f : Proc Standard.Ctx Standard.Op Standard.Cut}
    (trace : Visit (Step (graph f)) startState pc x) (atPC : f.blocks[pc]? = some (ctx, ins))
    (accessed : access ins = some (s,i)) (elided : (analyze f)[pc]? = some true) : InBounds x s i := by
  unfold analyze at elided
  cases solved : solve (graph f) [] with
  | none => simp [solved, Array.getElem?_replicate] at elided
  | some table =>
    simp only [solved, Array.getElem?_mapIdx, List.getElem?_toArray, atPC, Option.map_some,
      Option.some.injEq] at elided
    have elided : (table[pc]?).join.any (fun facts => (access ins).any fun (s, i) => proves facts s i) = true :=
      Option.some.inj elided
    rw [accessed] at elided
    cases atBlock : (table[pc]?).join with
    | none => rw [atBlock] at elided; contradiction
    | some facts => exact inBounds_on_visit solved (fun _ h => by cases h) trace atBlock (by rwa [atBlock] at elided)

end Vive.Analysis.Bounds
