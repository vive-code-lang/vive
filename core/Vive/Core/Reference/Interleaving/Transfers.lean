-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Sound
import Vive.Core.Reference.Interleaving.Scheduler

namespace Vive.Core.Reference.Interleaving

theorem gather_at (s : Slots) (arm : Parallel.Arm) (j : Fin arm.slots.length) :
    (gather s arm)[j.val]! = s[arm.slots[j]]! := by
  rw [getElem!_pos _ _ (by simp [gather,j.isLt])]
  simp [gather,gatherArgs]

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
def ExclusiveAt (sizes : Widths) (s : Slots) (i j : Nat) (write : Bool) : Prop :=
  ∀ x y, i ≠ j → write →
    s[i]! = some (.byteView x) → s[j]! = some (.byteView y) →
    ∀ r pos, covers (extent (sizes i) x) r pos → ¬covers (extent (sizes j) y) r pos

def Exclusive (sizes : Widths) (d : Proc) (s : Slots) : Prop :=
  ∀ i j, ExclusiveAt sizes s i j (Hosted.editable d i)

/-- The formal argument controls writes. Compare its actual slot with
    every slot participating in this call or parallel dispatch. -/
def ExclusiveOn (sizes : Widths) (target : Proc) (s : Slots) (xs peers : List Nat) :=
  ∀ i : Fin xs.length, ∀ j ∈ peers, ExclusiveAt sizes s xs[i] j (Hosted.editable target i)

private theorem ExclusiveOn.split (h : ExclusiveOn sizes d s xs (ls ++ rs)) :
    ExclusiveOn sizes d s xs ls ∧ ExclusiveOn sizes d s xs rs := by
  simpa only [ExclusiveOn,List.mem_append,or_imp,forall_and] using h

def Widths.passed (sizes : Widths) (xs : List Nat) (given : Widths) :=
  ∀ (i : Nat) (hi : i < xs.length), given i = sizes xs[i]

private theorem disjoint {c : Arm p arm} (right : Parallel.Arm)
    (mine : Widths.passed sizes arm.slots c.widths) (same : Widths.passed sizes right.slots given)
    (separate : ∀ i ∈ arm.slots, ∀ j ∈ right.slots, i ≠ j)
    (allowed : ExclusiveOn sizes c.proc.decl s arm.slots right.slots) :
    ∀ r i, c.writes s r i → ¬reads given (gather s right) r i := by
  intro r i ⟨j,n,x,write,v,touched⟩ ⟨k,y,w,read⟩
  obtain ⟨inside,hx⟩ := gather_origin v
  obtain ⟨other,hy⟩ := gather_origin w
  have l := List.getElem_mem inside
  have r' := List.getElem_mem other
  rw [←grantWidth write, show widths (inputs p c.proc) j = _ from mine j inside] at touched
  rw [same k other] at read
  exact allowed ⟨j,inside⟩ _ r' x y (separate _ l _ r') (inputs_mutable write) hx hy r i touched read

private theorem separateInputs {c : Arm p arm} (unique : arm.slots.Nodup)
    (same : Widths.passed sizes arm.slots c.widths)
    (allowed : ExclusiveOn sizes c.proc.decl s arm.slots arm.slots) : Separated c.widths (inputs p c.proc) (gather s arm) := by
  refine ⟨fun grant => grantWidth grant,?_⟩
  intro i j n x y different grant vx vy
  obtain ⟨l,lx⟩ := gather_origin vx
  obtain ⟨r,ry⟩ := gather_origin vy
  have apart := List.pairwise_iff_getElem.mp unique
  have neq : arm.slots[i] ≠ arm.slots[j] := by
    by_cases less : i < j
    · exact apart i j l r less
    · exact Ne.symm (apart j i r l (by omega))
  rw [←grantWidth grant, show widths (inputs p c.proc) i = _ from same i l,same j r]
  exact allowed ⟨i,l⟩ _ (List.getElem_mem r) x y neq (inputs_mutable grant) lx ry

/-- Sibling separation follows from the caller's permissions and the
    checked capture map. There is no per-schedule hypothesis. -/
theorem Inputs.ofCaller {c : Certificate p q pc} (backed : Backed sizes s m)
    (ls : Widths.passed sizes c.site.left.slots c.left.widths)
    (rs : Widths.passed sizes c.site.right.slots c.right.widths)
    (lwrite : ExclusiveOn sizes c.left.proc.decl s c.site.left.slots (c.site.left.slots ++ c.site.right.slots))
    (rwrite : ExclusiveOn sizes c.right.proc.decl s c.site.right.slots (c.site.left.slots ++ c.site.right.slots))
    (left : Realizes (gather s c.site.left) (inputs p c.left.proc) (gather s c.site.left))
    (right : Realizes (gather s c.site.right) (inputs p c.right.proc) (gather s c.site.right)) :
    Inputs c s m := by
  have fit {given : Widths} (arm : Parallel.Arm) (same : Widths.passed sizes arm.slots given) : Backed given (gather s arm) m := by
    intro i v h
    obtain ⟨hi,hv⟩ := gather_origin h
    rw [same i hi]
    exact backed _ _ hv
  obtain ⟨l,r,apart⟩ := List.pairwise_append.mp c.site.separate
  obtain ⟨ll,lr⟩ := lwrite.split
  obtain ⟨rl,rr⟩ := rwrite.split
  exact ⟨left,right,fit _ ls,fit _ rs,separateInputs l ls ll,separateInputs r rs rr,
    disjoint _ ls rs apart lr,disjoint _ rs ls (fun i hi j hj => Ne.symm (apart j hj i hi)) rl⟩

/-- There is exactly one slot for each captured token. -/
theorem Conserves.position (kept : Conserves entry row) (incoming : k ∈ tokens entry) :
    ∃ j : Fin row.size, row[j.val]!.token = some k ∧
      ∀ i : Fin row.size, row[i.val]!.token = some k → i = j := by
  rw [Conserves,tokens_toList row] at kept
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

private theorem Cell.same {cell : Cell} {value : Option Value} (h : cell.holds args value)
    (token : cell.token = some k) (whole : cell.isPayload = false) : value = args[k]! := by
  cases cell <;> simp [Cell.token] at token <;> try contradiction
  case words => rw [← token.2]; exact h.1
  all_goals subst k
  case owned => exact h.1
  case reference => obtain ⟨_,_,eq,_⟩ := h; exact eq
  case slice => obtain ⟨_,_,_,_,eq,_⟩ := h; exact eq
  case bytes => obtain ⟨_,_,eq⟩ := h; exact eq
  case boxed => obtain ⟨_,_,eq,_⟩ := h; exact eq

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
  have incoming := entry.incoming root (fun _ ok => by cases Entry.Data.shape ok)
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
    obtain ⟨v,init,slot,_⟩ := holds
    exact .inr ⟨v,init,slot⟩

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
    rw [moveArgs_value,if_pos here]
  · intro other
    have ml : i ∉ site.left.slots := fun h => other (List.mem_append.mpr (.inl h))
    have mr : i ∉ site.right.slots := fun h => other (List.mem_append.mpr (.inr h))
    simp only [CallInventory.value_eq_join,Range.restore_unpassed _ _ _ _ mr,
      Range.restore_unpassed _ _ _ _ ml,moveArgs_join,if_neg other,true_and]
  · intro j atSlot
    have mr : i ∉ site.right.slots := fun h => apart i (List.mem_of_getElem? atSlot) i h rfl
    rw [CallInventory.value_eq_join,Range.restore_unpassed _ _ _ _ mr,Range.restore_unique left atSlot]
    · rfl
    · simpa only [moveArgs_size] using inside
  · intro j atSlot
    rw [CallInventory.value_eq_join,Range.restore_unique right atSlot]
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

/-- The shared-memory schedule projects to the actual frame history:
    history deliberately allows new memory at every primitive. This is
    a statement about slots, independent of serial memory equivalence. -/
theorem resume {a : Scheduler.Activation} {c : Certificate p a.frame.proc a.frame.pc}
    (st : Status policy a c (.active resumed))
    (gate : serialGate a.frame.proc.decl.body[a.frame.pc]!.totalFork c.site.leftPC c.site.unstarted)
    (past : History p policy a.frame.proc start a.frame.pc a.frame.slots) :
    History p policy a.frame.proc start resumed.frame.pc resumed.frame.slots := by
  cases st with
  | unstarted denied =>
    exact rejected (ParallelReturn.site_calls _ _ _ c.found).2.1 (Bool.or_eq_false_iff.mp denied).1 past
  | done allowed left right =>
    exact completed c.found (serial_start gate allowed) past c.left.found c.right.found left.path right.path

/-- The caller can reuse its ordinary frame proof on the continuation of
    an arbitrary joined history, including launch refusal. -/
theorem resumed_occupancy {a : Scheduler.Activation} {c : Certificate p a.frame.proc a.frame.pc}
    (st : Status policy a c (.active resumed))
    (gate : serialGate a.frame.proc.decl.body[a.frame.pc]!.totalFork c.site.leftPC c.site.unstarted)
    (cert : FrameOccupancy.Composition.Certificate source p name)
    (resolved : p.findProc? name = some a.frame.proc)
    (prepared : FrameOccupancy.Composition.Inputs p.records a.frame.proc.decl args)
    (past : History p policy a.frame.proc (entrySlots a.frame.proc args) a.frame.pc a.frame.slots) :
    ∃ rows, Check.flowStates source a.frame.proc.decl a.frame.proc.code p.withoutErr (CallFrame.infer p) = .ok rows ∧
      FrameOccupancy.Realizes (rows[resumed.frame.pc]?.join.getD #[]) resumed.frame.slots :=
  FrameOccupancy.Composition.history cert resolved prepared (resume st gate past)

end Vive.Core.Reference.Interleaving
