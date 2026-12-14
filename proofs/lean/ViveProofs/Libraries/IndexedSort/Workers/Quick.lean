-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Workers.Partition
import ViveProofs.Libraries.IndexedSort.Workers.Segments

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

namespace Quick

structure Call where
  lo : Nat
  hi : Nat
  depth : Nat

end Quick

namespace Mutable

variable {α σ : Type} {row : Receiver}

structure Bounds (v : Range α σ) (lo hi : Nat) : Prop where
  order : lo ≤ hi
  limit : hi ≤ v.n

structure QuickLayout (p : Checked) (row : Receiver) where
  tuning : Tuning p
  quick : Target p
  heap : Target p
  partition : Target p
  insertion : Target p
  quick_ : Body quick.proc (quickBody row.inputs tuning.leaf.name partition.name quick.name insertion.name heap.name) 10

namespace Quick

abbrev Call := IndexedSort.Quick.Call

def segment (row : Receiver) (v : Range α σ) (lo hi : Nat) (xs : σ) :=
  row.args (v.root xs) ++ #[reg (v.pos lo),reg (v.pos hi)]

def inserted (row : Receiver) (v : Range α σ) (lo hi : Nat) (xs : σ) (signal : Option Value) :=
  row.args (v.root xs) ++ #[reg (v.pos lo),reg (v.pos hi),word 0,signal]

def divided (row : Receiver) (v : Range α σ) (lo hi : Nat) (xs : σ) (bounds : Option (Nat × Nat)) :=
  row.args (v.root xs) ++ #[reg (v.pos lo),reg (v.pos hi),
    bounds.bind fun lr => reg (v.pos lr.1),bounds.bind fun lr => reg (v.pos lr.2)]

/-- Each delegate executes on the same selected range. It may leave a
    permutation of that range on refusal. -/
structure Delegates (g : QuickLayout p row) (v : Range α σ) (pol : RunPolicy) (plain : Bool) : Prop where
  heap {xs : σ} {lo hi : Nat} (band : Bounds v lo hi) (valid : v.ready xs) :
    Produces p pol (Machine.frame g.heap.proc (segment row v lo hi xs)) (v.mem xs)
      (v.exit (segment row v lo hi) (ResultRange v.order lo hi (v.read xs)))
  insert {xs : σ} {lo hi : Nat} (band : Bounds v lo hi) (safe : v.pos (lo+1) < UInt64.size) (valid : v.ready xs) :
    ∃ fuel st ys, Returns p pol fuel (Machine.frame g.insertion.proc (inserted row v lo hi xs none))
      (v.mem xs) st.ok (inserted row v lo hi ys st.signal) (v.mem ys) ∧
      v.ready ys ∧ (st = .refused → v.mayRefuse) ∧ Repaired plain v.order lo hi false (v.read xs) st (v.read ys)
  partition {xs : σ} {lo hi : Nat} (valid : v.ready xs) (limit : hi ≤ v.n) (inside : lo < hi) :
    ∃ fuel ys bounds, Returns p pol fuel (Machine.frame g.partition.proc (divided row v lo hi xs none))
      (v.mem xs) bounds.isSome (divided row v lo hi ys bounds) (v.mem ys) ∧
      v.ready ys ∧ Edits lo hi (v.read xs) (v.read ys) ∧
      match bounds with
      | none => v.mayRefuse
      | some (l,r) => ∃ pivot, Split v.order pivot lo l r hi (v.read ys)

def args (row : Receiver) (v : Range α σ) (call : Call) (data : σ) : Slots :=
  row.args (v.root data) ++ #[reg (v.pos call.lo),reg (v.pos call.hi),reg call.depth]

def result (row : Receiver) (v : Range α σ) (call : Call) (lo hi : Nat) (data : σ) :=
  v.exit (args row v call) (ResultRange v.order lo hi (v.read data))

def entry (row : Receiver) (v : Range α σ) (data : σ) (c : Call) (t : Bank) :=
  let b := (row.bank (v.root data) t).set row.size (reg (v.pos c.lo))
  (b.set (row.size+1) (reg (v.pos c.hi))).set (row.size+2) (reg c.depth)

def state (row : Receiver) (v : Range α σ) (data : σ) (c : Call) (d lo hi : Nat) (t : Bank) :=
  let b := ((t.set (row.size+3) none).set (row.size+4) none).set (row.size+5) none
  let b := (entry row v data c b).put (row.size+12) 0
  ((b.set (row.size+6) (reg (v.pos lo))).set (row.size+7) (reg (v.pos hi))).set (row.size+8) (reg d)

def sides (row : Receiver) (v : Range α σ) (data : σ) (c : Call) (d lo l r hi : Nat) (t : Bank) :=
  ((state row v data c d lo hi t).set (row.size+3) (reg (v.pos l))).set (row.size+4) (reg (v.pos r))

abbrev PC (g : QuickLayout p row) (pol : RunPolicy) := At p pol g.quick.proc (row.size+13)

/-- Each iteration retains the original arguments after the receiver.
    The start bound lets insertion initialize its cursor at the next index. -/
def Loop (g : QuickLayout p row) (pol : RunPolicy) (v : Range α σ) (d : Nat) :=
  ∀ c lo hi data, v.ready data → Bounds v lo hi → v.pos (lo+1) < UInt64.size → ∀ b,
    PC g pol 4 (v.mem data) (state row v data c d lo hi b) (result row v c lo hi data)

section

variable {data t : σ} {v : Range α σ} {g : QuickLayout p row} {c : Call} (go : Loop g pol v d)

private theorem init (call : Call) :
    args row v call data ++ Array.replicate 10 none = packed (row.size+13) (entry row v data call Bank.empty) := by
  cases row <;> simp [packed,← Array.toList_inj,args,Receiver.args] <;> rfl

theorem Loop.invoke (go : Loop g pol v d) (ready : v.ready data) (band : Bounds v lo hi)
    (safe : v.pos (lo+1) < UInt64.size) :
    let call : Call := ⟨lo,hi,d⟩
    Produces p pol (Machine.frame g.quick.proc (args row v call data)) (v.mem data) (result row v call lo hi data) := by
  let call : Call := ⟨lo,hi,d⟩
  refine Produces.start g.quick_ ?_ (init call)
  refine At.set (g.quick_.site 0) 0 slots_rfl ?_
  refine At.set (g.quick_.site 1) (v.pos lo).toUInt64 slots_rfl ?_
  refine At.set (g.quick_.site 2) (v.pos hi).toUInt64 slots_rfl ?_
  refine At.set (g.quick_.site 3) d.toUInt64 slots_rfl ?_
  have clear (i : Nat) : Bank.empty.set i none = Bank.empty := by
    funext j
    simp [Bank.set,Bank.empty]
  have started := go call lo hi data ready band safe Bank.empty
  simp only [state,clear] at started
  exact started

include go in
theorem resume (ready : v.ready data) (band : Bounds v lo hi) (safe : v.pos (lo+1) < UInt64.size) (b : Bank) :
    PC g pol 22 (v.mem data) (sides row v data c d lo l r hi b) (result row v c lo hi data) := by
  refine At.drop (g.quick_.site 22) (v.pos l).toUInt64 slots_rfl ?_
  refine At.drop (g.quick_.site 23) (v.pos r).toUInt64 slots_rfl (At.jump (g.quick_.site 24) ?_)
  exact At.rebase (go _ _ _ _ ready band safe) slots_rfl

theorem refused (g : QuickLayout p row) (ready : v.ready t) (deny : v.mayRefuse)
    (edits : Edits lo hi (v.read data) (v.read t))
    (held : Prefix (args row v c t) (packed (row.size+13) s)) : PC g pol 27 (v.mem t) s (result row v c lo hi data) :=
  At.finish (g.quick_.site 27) (args row v c t) held ⟨t,rfl,rfl,ready,fun _ => deny,.refused edits⟩

theorem before (h : PC g pol pc m s (result row v c lo hi t)) (edits : Edits lo hi (v.read data) (v.read t)) :
    PC g pol pc m s (result row v c lo hi data) := by
  apply h.weaken
  rintro ok out u ⟨ys,mem_,fields,live,allow,done⟩
  exact ⟨ys,mem_,fields,live,allow,done.before edits⟩

theorem leaf (g : QuickLayout p row) (a : Delegates g v pol plain) (ready : v.ready data) (band : Bounds v lo hi)
    (safe : v.pos (lo+1) < UInt64.size) (b : Bank) :
    PC g pol 6 (v.mem data) (state row v data c d lo hi b) (result row v c lo hi data) := by
  obtain ⟨fuel,st,t,ran,live,allow,inserted⟩ := a.insert band safe ready
  refine At.call g.insertion (g.quick_.site 6) (fun b => (b.set 0 (v.root t)).set (row.size+5) st.signal) ran slots_rfl
    (restore_pair slots_rfl (by cases row <;> simp [Receiver.inputs])) ?_
  cases st with
  | refused => exact refused g live (allow rfl) inserted.edits slots_rfl
  | stopped => have := inserted.stopped rfl; contradiction
  | complete =>
    exact At.finish (g.quick_.site 7) (args row v c t) slots_rfl
      ⟨t,rfl,rfl,live,by simp,inserted.edits,fun _ => inserted.sorted rfl⟩

theorem fallback (g : QuickLayout p row) (a : Delegates g v pol plain) (ready : v.ready data)
    (band : Bounds v lo hi) (b : Bank) :
    PC g pol 25 (v.mem data) (state row v data c d lo hi b) (result row v c lo hi data) := by
  refine Mutable.resume (r := row) (v := v) g.heap (g.quick_.site 25) (a.heap band ready)
    slots_rfl (fun _ => slots_rfl) ?_
  rintro ok t ⟨valid,permit,heap⟩
  cases ok with
  | false => exact refused g valid (permit rfl) heap.edits slots_rfl
  | true => exact At.finish (g.quick_.site 26) (args row v c t) slots_rfl ⟨t,rfl,rfl,valid,permit,heap⟩

private def widths (row : Receiver) (v : Range α σ) (data : σ) (c : Call) (d lo l r hi : Nat) (t : Bank) :=
  ((sides row v data c d lo l r hi t).set (row.size+10) (reg (l-lo))).set (row.size+11) (reg (hi-r))

variable {key : α} (s : Split v.order key lo l r hi (v.read data)) (valid : hi ≤ v.n)

include go s valid in
private theorem leftFirstTail (ready : v.ready t) (initial : ResultRange v.order lo l (v.read data) true (v.read t))
    (safe : v.pos (r+1) < UInt64.size) (b : Bank) :
    PC g pol 17 (v.mem t) (sides row v t c d lo l r hi b) (result row v c lo hi data) := by
  have low := s.start
  have mid := s.middle
  have high := s.stop
  have band : Bounds v r hi := ⟨by omega,by omega⟩
  refine At.set (g.quick_.site 17) (v.pos r).toUInt64 slots_rfl ?_
  refine At.jump (g.quick_.site 18) ?_
  apply At.weaken (At.rebase (resume (c := c) (l := l) (r := r) go ready band safe) slots_rfl)
  rintro ok out u ⟨ys,mem_,same,live,allow,done⟩
  exact ⟨ys,mem_,same,live,allow,s.leftFirst initial done⟩

include go s valid in
private theorem leftFirst (ready : v.ready data) (safe : v.pos (lo+1) < UInt64.size) (longer : r < hi) (b : Bank) :
    PC g pol 15 (v.mem data) (widths row v data c d lo l r hi b) (result row v c lo hi data) := by
  have size := v.sized
  have low := s.start
  have mid := s.middle
  have high := s.stop
  have band : Bounds v lo l := ⟨by omega,by omega⟩
  have next : v.pos (r+1) < UInt64.size := v.bound (by omega)
  refine At.lt (g.quick_.site 15) (i := 1) (j := l-lo) (by decide) (by omega) slots_rfl slots_rfl ?_ ?_
  · intro large
    have call := go.invoke ready band safe
    refine Mutable.resume (r := row) (v := v) g.quick (g.quick_.site 16) call slots_rfl (fun _ => slots_rfl) ?_
    rintro ok t ⟨live,allow,first⟩
    cases ok with
    | true => exact At.rebase (leftFirstTail go s valid live first next) slots_rfl
    | false => exact refused g live (allow rfl) (first.edits.extend (by omega) (by omega)) slots_rfl
  · intro small
    have first : ResultRange v.order lo l (v.read data) true (v.read data) := .small (by omega)
    exact At.rebase (leftFirstTail go s valid ready first next) slots_rfl

include go s valid in
private theorem rightFirstTail (ready : v.ready t) (initial : ResultRange v.order r hi (v.read data) true (v.read t))
    (safe : v.pos (lo+1) < UInt64.size) (b : Bank) :
    PC g pol 21 (v.mem t) (sides row v t c d lo l r hi b) (result row v c lo hi data) := by
  have low := s.start
  have mid := s.middle
  have high := s.stop
  have band : Bounds v lo l := ⟨by omega,by omega⟩
  refine At.set (g.quick_.site 21) (v.pos l).toUInt64 slots_rfl ?_
  apply At.weaken (At.rebase (resume (c := c) (l := l) (r := r) go ready band safe) slots_rfl)
  rintro ok out u ⟨ys,mem_,same,live,allow,done⟩
  exact ⟨ys,mem_,same,live,allow,s.rightFirst initial done⟩

include go s valid in
private theorem rightFirst (ready : v.ready data) (safe : v.pos (lo+1) < UInt64.size) (b : Bank) :
    PC g pol 19 (v.mem data) (widths row v data c d lo l r hi b) (result row v c lo hi data) := by
  have size := v.sized
  have low := s.start
  have mid := s.middle
  have high := s.stop
  have band : Bounds v r hi := ⟨by omega,by omega⟩
  refine At.lt (g.quick_.site 19) (i := 1) (j := hi-r) (by decide) (by omega) slots_rfl slots_rfl ?_ ?_
  · intro large
    have call := go.invoke ready band (v.bound (by omega))
    refine Mutable.resume (r := row) (v := v) g.quick (g.quick_.site 20) call slots_rfl (fun _ => slots_rfl) ?_
    rintro ok t ⟨live,allow,first⟩
    cases ok with
    | true => exact At.rebase (rightFirstTail go s valid live first safe) slots_rfl
    | false => exact refused g live (allow rfl) (first.edits.extend (by omega) (by omega)) slots_rfl
  · intro small
    have first : ResultRange v.order r hi (v.read data) true (v.read data) := .small (by omega)
    exact At.rebase (rightFirstTail go s valid ready first safe) slots_rfl

include go s valid in
/-- Recurse on the shorter side, and reuse this frame for the other side. -/
theorem choose (ready : v.ready data) (safe : v.pos (lo+1) < UInt64.size) (b : Bank) :
    PC g pol 12 (v.mem data) (sides row v data c d lo l r hi b) (result row v c lo hi data) := by
  have size := v.sized
  have low := s.start
  have mid := s.middle
  have high := s.stop
  refine At.bin (g.quick_.site 12) (v.span low) slots_rfl ?_
  refine At.bin (g.quick_.site 13) (v.span high) slots_rfl ?_
  refine At.lt (g.quick_.site 14) (i := l-lo) (j := hi-r) (by omega) (by omega) slots_rfl slots_rfl ?_ ?_
  · intro h
    exact leftFirst go s valid ready safe (by omega) b
  · intro _
    exact rightFirst go s valid ready safe b

end

variable {data t : σ} {v : Range α σ} {c : Call} (g : QuickLayout p row) (a : Delegates g v pol plain)

include a in
private theorem divide (go : Loop g pol v d) (ready : v.ready data) (band : Bounds v lo hi)
    (nonempty : lo < hi) (safe : v.pos (lo+1) < UInt64.size) (b : Bank) :
    PC g pol 11 (v.mem data) (state row v data c d lo hi b) (result row v c lo hi data) := by
  obtain ⟨fuel,t,bounds,ran,live,edits,split⟩ := a.partition ready band.limit nonempty
  let update (b : Bank) :=
    let b := (b.set 0 (v.root t)).set (row.size+3) (bounds.bind fun lr => reg (v.pos lr.1))
    b.set (row.size+4) (bounds.bind fun lr => reg (v.pos lr.2))
  refine At.call g.partition (g.quick_.site 11) update ran slots_rfl
    (restore_three slots_rfl (by cases row <;> simp [Receiver.inputs])) ?_
  cases bounds with
  | none => exact refused g live split edits slots_rfl
  | some pair =>
    obtain ⟨l,r⟩ := pair
    obtain ⟨pivot,divided⟩ := split
    apply before _ edits
    exact At.rebase (choose (c := c) go divided band.limit live safe) slots_rfl

include a in
private theorem start (ready : v.ready data) (band : Bounds v lo hi) (safe : v.pos (lo+1) < UInt64.size)
    (budget : ∀ b, lo < hi → PC g pol 8 (v.mem data) (state row v data c d lo hi b) (result row v c lo hi data))
    (b : Bank) :
    PC g pol 4 (v.mem data) (state row v data c d lo hi b) (result row v c lo hi data) := by
  refine At.bin (g.quick_.site 4) (v.span band.order) slots_rfl ?_
  have bound := v.sized
  have hi_ := band.limit
  obtain ⟨fuel,ran⟩ := Credit.threshold (pol := pol) (m := v.mem data) (i := hi-lo) g.tuning (by omega)
  refine At.call g.tuning.leaf (g.quick_.site 5) id ran slots_rfl (restore_keep slots_rfl) ?_
  by_cases size : hi-lo ≤ 16
  · rw [decide_eq_true size,if_pos rfl]
    exact At.rebase (leaf (d := d) (c := c) g a ready band safe) slots_rfl
  · rw [decide_eq_false size,if_neg (by decide)]
    exact At.rebase (fun b => budget b (by omega)) slots_rfl

include a in
/-- At positive budget every non-small range is partitioned. Both the
    recursive call and the tail loop consume one unit of that budget.
    At zero, the heap establishes the same postcondition. -/
theorem loop (limit : d < UInt64.size) : Loop g pol v d := by
  induction d with
  | zero =>
    intro c lo hi data ready band safe
    refine start g a ready band safe ?_
    intro b _
    exact At.test (g.quick_.site 8) true slots_rfl (At.jump (g.quick_.site 9) (fallback g a ready band b))
  | succ d ih =>
    intro c lo hi data ready band safe
    refine start g a ready band safe ?_
    intro b nonempty
    refine At.zero (g.quick_.site 8) (d+1).toUInt64 slots_rfl ?_ ?_
    · intro eq
      have e := congrArg UInt64.toNat eq
      rw [UInt64.toNat_ofNat_of_lt' limit] at e
      contradiction
    · intro _
      refine At.bin (g.quick_.site 10) (dec d) slots_rfl ?_
      exact At.rebase (divide g a (ih (by omega)) ready band nonempty safe) slots_rfl

include a in
theorem run (limit : d < UInt64.size) (ready : v.ready data) (band : Bounds v lo hi)
    (safe : v.pos (lo+1) < UInt64.size) :
    let c : Call := ⟨lo,hi,d⟩
    Produces p pol (Machine.frame g.quick.proc (args row v c data)) (v.mem data) (result row v c lo hi data) :=
  (loop g a limit).invoke ready band safe

end Quick

end Mutable

namespace Quick

def args (v : View α) (call : Call) : Slots := #[v.slot,reg (v.pos call.lo),reg (v.pos call.hi),reg call.depth]

def result (v : View α) (call : Call) (lo hi : Nat) (m : Memory) :=
  v.exit (args v call) (ResultRange v.order lo hi (v.read m))

theorem run (g : Kernel p q) (a : Access p pol g.h v) (limit : d < UInt64.size)
    (ready : v.ready m) (band : Band v lo hi) (safe : v.pos (lo+1) < UInt64.size) :
    let c : Call := ⟨lo,hi,d⟩
    Produces p pol (Machine.frame g.h.quick.proc (args v c)) m (result v c lo hi m) := by
  let layout : Mutable.QuickLayout p .view :=
    ⟨g.tuning,g.h.quick,g.h.heap,g.h.partition,g.h.insertion,g.quick⟩
  have proof : Mutable.Quick.Delegates layout v.mutable pol g.h.shape.plain := by
    constructor
    · intro xs lo hi part live
      apply (g.heapRange a ⟨part.order,part.limit⟩ live).weaken
      rintro ok out t ⟨same,valid,allow,done⟩
      exact ⟨t,rfl,same,valid,allow,done⟩
    · intro xs lo hi part inside live
      exact g.insertRange a ⟨part.order,part.limit⟩ live inside false
    · intro xs lo hi live high inside
      obtain ⟨fuel,_,_,ys,ran,pivot,_,b,rfl,rfl,valid,edits,split⟩ := Partition.run g a live high inside
      refine ⟨fuel,ys,b,ran,valid,edits,?_⟩
      cases b with
      | none => exact split
      | some pair => exact ⟨_,split⟩
  apply (Mutable.Quick.run layout proof limit ready ⟨band.order,band.limit⟩ safe).weaken
  rintro ok out t ⟨ys,rfl,same,valid,allow,done⟩
  exact ⟨same,valid,allow,done⟩

end Quick

end ViveProofs.Libraries.IndexedSort
