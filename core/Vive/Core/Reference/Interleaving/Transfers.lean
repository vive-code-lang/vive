-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Scheduler

namespace Vive.Core.Reference.Interleaving

theorem gather_at (s : Slots) (arm : Parallel.Arm) (j : Fin arm.slots.length) :
    (gather s arm)[j.val]! = s[arm.slots[j]]! := by
  rw [getElem!_pos _ _ (by simp [gather,j.isLt])]
  simp [gather]

private theorem gather_origin (seen : (gather s arm)[j]! = some x) :
    ∃ h : j < arm.slots.length, s[arm.slots[j]]! = some x := by
  have inside : j < arm.slots.length := by
    by_cases h : j < arm.slots.length
    · exact h
    · rw [getElem!_neg _ _ (by simpa [gather] using h)] at seen
      contradiction
  exact ⟨inside,(gather_at s arm ⟨j,inside⟩).symm.trans seen⟩

/-- Distinct live caller views cannot share a byte when one has exclusive
    access. Regions themselves can be shared. -/
def Exclusive (d : Proc) (s : Slots) : Prop :=
  ∀ (i j : Nat) x y, i ≠ j → (d.slots[i]!.ty == .mutbytes) = true →
    s[i]! = some (.byteView x) → s[j]! = some (.byteView y) →
    ∀ r pos, covers x r pos → ¬covers y r pos

private theorem disjoint {c : Arm p arm} (capture : c.captures d) (right : Parallel.Arm)
    (separate : ∀ i ∈ arm.slots, ∀ j ∈ right.slots, i ≠ j) (allowed : Exclusive d s) :
    ∀ r i, c.writes s r i → ¬ reads (gather s right) r i := by
  intro r i ⟨j,x,write,v,touched⟩ ⟨k,y,w,read⟩
  obtain ⟨inside,hx⟩ := gather_origin v
  obtain ⟨other,hy⟩ := gather_origin w
  have writable := (capture.2 ⟨j,inside⟩).2 write
  exact allowed _ _ x y (separate _ (List.getElem_mem inside) _ (List.getElem_mem other)) writable hx hy r i touched read

/-- Sibling separation follows from the caller's permissions and the
    checked capture map. There is no per-schedule hypothesis. -/
theorem Inputs.ofCaller {c : Certificate p q pc} (backed : Backed s m) (allowed : Exclusive q.decl s)
    (left : Realizes (gather s c.site.left) (inputs p c.left.proc) (gather s c.site.left))
    (right : Realizes (gather s c.site.right) (inputs p c.right.proc) (gather s c.site.right)) :
    Inputs c s m := by
  have fit (arm : Parallel.Arm) : Backed (gather s arm) m := by
    intro i v h
    obtain ⟨_,hv⟩ := gather_origin h
    exact backed _ _ hv
  have apart := (List.pairwise_append.mp c.site.separate).2.2
  exact ⟨left,right,fit _,fit _,disjoint c.actuals.1 _ apart allowed,
    disjoint c.actuals.2 _ (fun i hi j hj => Ne.symm (apart j hj i hi)) allowed⟩

/-- There is exactly one slot for each captured token. -/
theorem Conserves.position (kept : Conserves entry row) (incoming : k ∈ tokens entry) :
    ∃ j : Fin row.size, row[j.val]!.token = some k ∧
      ∀ i : Fin row.size, row[i.val]!.token = some k → i = j := by
  obtain ⟨cell,member,e⟩ := List.mem_filterMap.mp (kept.1.mem_iff.mpr incoming)
  obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp member
  rw [Array.getElem?_toList] at found
  obtain ⟨valid,rfl⟩ := Array.getElem?_eq_some_iff.mp found
  have unique := List.pairwise_iff_getElem.mp (List.pairwise_filterMap.mp kept.2)
  refine ⟨⟨j,valid⟩,by simpa only [getElem!_pos row j valid] using e,fun ⟨i,inside⟩ hit => ?_⟩
  rw [getElem!_pos row i inside] at hit
  have apart (a b : Nat) (ha : a < row.size) (hb : b < row.size)
      (one : row[a].token = some k) (two : row[b].token = some k) : ¬a < b := by
    intro lt
    have different := unique a b (by simpa using ha) (by simpa using hb) lt
    simp only [Array.getElem_toList] at different
    exact different k one k two rfl
  have := apart i j inside valid hit e
  have := apart j i valid inside e hit
  have : i = j := by omega
  subst i; rfl

private theorem Cell.same {cell : Cell} (h : cell.holds args value)
    (token : cell.token = some k) (whole : cell.isPayload = false) : value = args[k]! := by
  cases cell <;> simp [Cell.token] at token <;> try contradiction
  all_goals subst k
  case owned => exact h.1
  case words => exact h.1
  case reference => obtain ⟨_,_,eq,_⟩ := h; exact eq
  case slice => obtain ⟨_,_,_,_,eq,_⟩ := h; exact eq
  case bytes => obtain ⟨_,_,eq⟩ := h; exact eq
  case boxed => obtain ⟨_,_,eq⟩ := h; exact eq

/-- A derived loan names a resident of a slice still held at a unique
    slot of the same worker, even if the worker moved the slice. -/
theorem Realizes.resident {j : Nat} (entry : Realizes args (inputs p q) args) (held : Realizes args row s)
    (kept : Conserves (inputs p q) row) (loan : row[j]! = .derived k fields) :
    ∃ i : Fin row.size, row[i.val]!.token = some k ∧
      (∀ l : Fin row.size, row[l.val]!.token = some k → l = i) ∧
      ∃ v target, s[i.val]! = some v ∧ s[j]! = some (.reference target) ∧
        FrameOccupancy.Composition.Projection v (.reference target) := by
  have atLoan := held.slot j
  rw [loan] at atLoan
  obtain ⟨xs,lo,hi,index,x,root,target,found,_⟩ := atLoan
  have incoming := entry.incoming root (by intro k; cases k <;> simp [Scalar.accepts])
  obtain ⟨i,token,only⟩ := kept.position incoming
  have holder := held.slot i.val
  have whole : row[i.val]!.isPayload = false := by
    cases h : row[i.val]! <;> try rfl
    rw [h] at holder token
    cases Option.some.inj token
    obtain ⟨_,eq,_⟩ := holder
    cases eq.symm.trans root
  exact ⟨i,token,only,_,x,(Cell.same holder token whole).trans root,target,.cell (index := index) found⟩

/-- A suspended or active token denotes the original value, possibly
    opened at its single product field. A loan never changes target. -/
theorem Inventory.protected (st : Inventory p q args slots) (incoming : k ∈ tokens (inputs p q)) :
    ∃ row, Realizes args row slots ∧ ∃ j : Fin row.size, row[j.val]!.token = some k ∧
      (∀ i : Fin row.size, row[i.val]!.token = some k → i = j) ∧
      (slots[j.val]! = args[k]! ∨ ∃ x, args[k]! = some (.record [x]) ∧ slots[j.val]! = some x) := by
  obtain ⟨row,actual,kept⟩ := st
  obtain ⟨j,here,only⟩ := kept.position incoming
  refine ⟨row,actual,j,here,only,?_⟩
  have holds := actual.slot j.val
  by_cases whole : row[j.val]!.isPayload = false
  · exact .inl (Cell.same holds here whole)
  · cases h : row[j.val]! <;> simp [h,Cell.isPayload] at whole
    rw [h] at holds here
    cases Option.some.inj here
    exact .inr holds

/-- Each borrowed formal restores the exact descriptor or Reference target
    to its own position, including two aliases with equal values. -/
theorem Finished.loan (done : Finished p q args slots ok) (prepared : Realizes args (inputs p q) args)
    (i : Fin q.decl.args.length) (borrowed : q.decl.args[i].ty.isBorrowed = true) :
    slots[i.val]! = args[i.val]! := by
  obtain ⟨row,actual,_,ret⟩ := done
  obtain ⟨_,eq,whole⟩ := ret.1 i
  have same := eq borrowed
  rcases inputs_borrowed (p := p) i borrowed with empty|token
  · have old := prepared.slot i.val
    have now := actual.slot i.val
    rw [same,empty] at now
    rw [empty] at old
    exact Eq.trans now (Eq.symm old)
  · exact Cell.same (actual.slot i.val) (same ▸ token) whole

/-- On either return the unique slot for a captured token is an output
    formal carrying the complete original value. -/
theorem Finished.transfer (done : Finished p q args slots ok) (incoming : k ∈ tokens (inputs p q)) :
    ∃ row, Realizes args row slots ∧ ∃ j : Fin q.decl.args.length,
      slots[j.val]! = args[k]! ∧ row[j.val]!.token = some k ∧
      ∀ i : Fin row.size, row[i.val]!.token = some k → i.val = j.val := by
  obtain ⟨row,actual,kept,ret⟩ := done
  obtain ⟨j,here,only⟩ := kept.position incoming
  let out : Fin q.decl.args.length := ⟨j.val,ret.2.1 j (by simp [here])⟩
  exact ⟨row,actual,out,Cell.same (actual.slot j.val) here (ret.1 out).2.2,here,
    fun i atSlot => congrArg Fin.val (only i atSlot)⟩

private theorem restored {positions : List Nat} {i j : Nat} {caller returned : Slots} (unique : positions.Nodup)
    (formal : positions[j]? = some i) (inside : i < caller.size) :
    (restoreArgs caller positions returned)[i]? = some returned[j]! := by
  obtain ⟨valid,atIndex⟩ := List.getElem?_eq_some_iff.mp formal
  have layout : positions = positions.take j ++ i :: positions.drop (j+1) := by
    conv => lhs; rw [← List.take_append_drop j positions,List.drop_eq_getElem_cons valid,atIndex]
  rw [layout] at unique ⊢
  have last := (List.pairwise_append.mp unique).2.1
  have alone : i ∉ positions.drop (j+1) := (List.nodup_cons.mp last).1
  rw [Range.restore_last_actual _ _ _ _ _ inside alone,List.length_take_of_le (Nat.le_of_lt valid)]

/-- Join publishes exactly the left or right formal at each captured place.
    The suspended caller retains every other slot, including its loans. -/
theorem placement (a : Scheduler.Activation) (site : Parallel.Site) (l r : Bool)
    (xs ys : Slots) (b : Array System.Row) (i : Nat) (inside : i < a.frame.slots.size) :
    let parked := (suspend a site).frame.slots
    let resumed := (joined a site l r xs ys b).frame.slots
    (i ∈ site.left.slots ++ site.right.slots → parked[i]! = none) ∧
    (i ∉ site.left.slots ++ site.right.slots → parked[i]! = a.frame.slots[i]! ∧ resumed[i]! = a.frame.slots[i]!) ∧
    (∀ j : Nat, site.left.slots[j]? = some i → resumed[i]! = xs[j]!) ∧
    (∀ j : Nat, site.right.slots[j]? = some i → resumed[i]! = ys[j]!) := by
  dsimp only [joined,suspend]
  obtain ⟨left,right,apart⟩ := List.pairwise_append.mp site.separate
  refine ⟨?_,?_,?_,?_⟩
  · intro here
    rw [CallInventory.value_eq_join,CallCustody.saved_slot,if_pos here]
  · intro other
    have ml : i ∉ site.left.slots := fun h => other (List.mem_append.mpr (.inl h))
    have mr : i ∉ site.right.slots := fun h => other (List.mem_append.mpr (.inr h))
    simp only [CallInventory.value_eq_join,Range.restore_unpassed _ _ _ _ mr,
      Range.restore_unpassed _ _ _ _ ml,CallCustody.saved_slot,if_neg other,true_and]
  · intro j atSlot
    have mr : i ∉ site.right.slots := fun h => apart i (List.mem_of_getElem? atSlot) i h rfl
    rw [CallInventory.value_eq_join,Range.restore_unpassed _ _ _ _ mr,restored left atSlot]
    · rfl
    · simpa only [moveArgs_size] using inside
  · intro j atSlot
    rw [CallInventory.value_eq_join,restored right atSlot]
    · rfl
    · simpa only [restoreArgs_size,moveArgs_size] using inside

def Published (c : Arm p arm) (before after : Slots) (ok : Bool) : Prop :=
  (∀ j : Fin c.proc.decl.args.length,
    let i := arm.slots[j.val]!
    after[i]!.isSome = c.proc.decl.liveOnExit ok c.proc.decl.args[j] ∧
      (c.proc.decl.args[j].ty.isBorrowed = true → after[i]! = before[i]!)) ∧
  ∀ k ∈ tokens (inputs p c.proc), ∃ j : Fin c.proc.decl.args.length,
    after[arm.slots[j.val]!]! = (gather before arm)[k]!

private theorem publish {c : Arm p arm} (capture : c.captures d) (size : before.size = d.slots.length)
    (ready : Realizes (gather before arm) (inputs p c.proc) (gather before arm))
    (done : Finished p c.proc (gather before arm) slots ok)
    (place : ∀ i < before.size, ∀ j : Nat, arm.slots[j]? = some i → after[i]! = slots[j]!) :
    Published c before after ok := by
  have receipt (j : Fin c.proc.decl.args.length) :
      after[arm.slots[j.val]!]! = slots[j.val]! ∧ (gather before arm)[j.val]! = before[arm.slots[j.val]!]! := by
    have inside : j.val < arm.slots.length := capture.1.symm ▸ j.isLt
    let pos : Fin arm.slots.length := ⟨j.val,inside⟩
    rw [getElem!_pos arm.slots _ inside]
    exact ⟨place _ (size.symm ▸ (capture.2 pos).1) _ (List.getElem?_eq_getElem inside),gather_at before arm pos⟩
  constructor
  · intro j
    dsimp only
    rw [(receipt j).1]
    exact ⟨done.occupancy j,fun loan => (done.loan ready j loan).trans (receipt j).2⟩
  · intro k token
    obtain ⟨_,_,j,same,_⟩ := done.transfer token
    exact ⟨j,(receipt j).1.trans same⟩

/-- At the actual continuation each captured loan is back in its place,
    each owner is in a declared result or retained input, and all uncaptured
    positions are unchanged. The unstarted case retains the entire frame. -/
theorem Status.returns {a : Scheduler.Activation} {c : Certificate p a.frame.proc a.frame.pc}
    (st : Status policy a c (.active resumed)) (ready : Inputs c a.frame.slots m)
    (size : a.frame.slots.size = a.frame.proc.decl.slots.length) :
    (resumed.frame.pc = c.site.unstarted ∧ resumed.frame.slots = a.frame.slots) ∨
    ∃ l r, resumed.frame.pc = c.site.continuation l r ∧
      Published c.left a.frame.slots resumed.frame.slots l ∧ Published c.right a.frame.slots resumed.frame.slots r ∧
      ∀ i < a.frame.slots.size, i ∉ c.site.left.slots ++ c.site.right.slots → resumed.frame.slots[i]! = a.frame.slots[i]! := by
  cases st with
  | unstarted _ => exact .inl ⟨rfl,rfl⟩
  | @done xs l ys r banks _ left right =>
    let frame := placement a c.site l r xs ys banks
    exact .inr ⟨l,r,rfl,
      publish c.actuals.1 size ready.left left.finished (fun i valid => (frame i valid).2.2.1),
      publish c.actuals.2 size ready.right right.finished (fun i valid => (frame i valid).2.2.2),
      fun i valid other => ((frame i valid).2.1 other).2⟩

def ReturnedAt (p : Checked) (policy : RunPolicy) (q : CheckedProc) (args slots : Slots) (ok : Bool) : Prop :=
  ∃ pc, History p policy q (entrySlots q args) pc slots ∧ q.code[pc]? = some (.ret ok)

private theorem arrived {arm : Parallel.Arm} (found : Machine.findProc p arm.name = .ok child)
    (a : ReturnedAt p policy child (gather s arm) out tag)
    (before : History p policy q start pc s)
    (call : q.code[pc]? = some (.step (.call arm.name types arm.slots []) yes no)) :
    History p policy q start (if tag then yes else no) (restoreArgs (moveArgs s arm.slots) arm.slots out) := by
  obtain ⟨pc',path,stop⟩ := a
  exact .call before call (prepare_empty _ _) (procedure found) path stop

/-- Project an arbitrary nested scheduler join to ordinary frame history.
    No equality of the two workers' memory histories is needed. -/
theorem completed (site : Parallel.site q pc = .ok fork) (launch : policy.admitParallel = true)
    (past : History p policy q start pc s)
    (lf : Machine.findProc p fork.left.name = .ok lp) (rf : Machine.findProc p fork.right.name = .ok rp)
    (left : ReturnedAt p policy lp (gather s fork.left) xs l)
    (right : ReturnedAt p policy rp (gather s fork.right) ys r) :
    History p policy q start (fork.continuation l r)
      (restoreArgs (restoreArgs (moveArgs s (fork.left.slots ++ fork.right.slots)) fork.left.slots xs) fork.right.slots ys) := by
  obtain ⟨_,gate,⟨_,lh⟩,⟨_,yes,no⟩⟩ := ParallelReturn.site_calls _ _ _ site
  have take := History.op past gate (m := {}) (out := ⟨policy.admitParallel,s,{}⟩) rfl
  simp only [launch,↓reduceIte] at take
  let after := restoreArgs (moveArgs s fork.left.slots) fork.left.slots xs
  have unchanged : gather after fork.right = gather s fork.right := by
    unfold gather
    apply congrArg List.toArray
    apply List.map_congr_left
    intro i member
    have same := (ParallelReturn.sibling_captures fork s xs ys).1 i member
    simp only [CallInventory.value_eq_join, after, same]
  rw [← unchanged] at right
  have mid := arrived lf left take lh
  rw [ParallelReturn.joined_slots]
  cases l
  · exact arrived (tag := r) rf right mid no
  · exact arrived (tag := r) rf right mid yes

theorem rejected (site : q.code[pc]? = some (.step .joinStart yes no))
    (deny : policy.admitParallel = false) (past : History p policy q start pc s) :
    History p policy q start no s := by
  have take := History.op past site (m := {}) (out := ⟨policy.admitParallel,s,{}⟩) rfl
  simpa only [deny,Bool.false_eq_true,if_false] using take

/-- The shared-memory schedule projects to the actual frame history:
    history deliberately allows new memory at every primitive. This is
    a statement about slots, independent of serial memory equivalence. -/
theorem resume {a : Scheduler.Activation} {c : Certificate p a.frame.proc a.frame.pc}
    (st : Status policy a c (.active resumed))
    (conditional : a.frame.proc.decl.body[a.frame.pc]!.totalFork = false)
    (past : History p policy a.frame.proc start a.frame.pc a.frame.slots) :
    History p policy a.frame.proc start resumed.frame.pc resumed.frame.slots := by
  cases st with
  | unstarted denied =>
    have denied' : policy.admitParallel = false := by simpa [launches,conditional] using denied
    exact rejected (ParallelReturn.site_calls _ _ _ c.found).2.1 denied' past
  | done allowed left right =>
    have on : policy.admitParallel = true := by simpa [launches,conditional] using allowed
    exact completed c.found on past c.left.found c.right.found left.path right.path

/-- The caller can reuse its ordinary frame proof on the continuation of
    an arbitrary joined history, including launch refusal. -/
theorem resumed_occupancy {a : Scheduler.Activation} {c : Certificate p a.frame.proc a.frame.pc}
    (st : Status policy a c (.active resumed))
    (conditional : a.frame.proc.decl.body[a.frame.pc]!.totalFork = false)
    (cert : FrameOccupancy.Composition.Certificate source p name)
    (resolved : p.findProc? name = some a.frame.proc)
    (prepared : FrameOccupancy.Composition.Inputs p.records a.frame.proc.decl args)
    (past : History p policy a.frame.proc (entrySlots a.frame.proc args) a.frame.pc a.frame.slots) :
    ∃ rows, Check.flowStates source a.frame.proc.decl a.frame.proc.code p.withoutErr = .ok rows ∧
      FrameOccupancy.Realizes (rows[resumed.frame.pc]?.join.getD #[]) resumed.frame.slots :=
  FrameOccupancy.Composition.history cert resolved prepared (resume st conditional past)

end Vive.Core.Reference.Interleaving
