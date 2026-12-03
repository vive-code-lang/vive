-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Sort.Segments
import ViveProofs.Libraries.IndexedSort.Workers.Quick

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Unstable

namespace Quick

abbrev Call := IndexedSort.Quick.Call

def args (v : Window) (call : Call) (data : Storage) : Slots := v.childArgs data ++ #[reg call.lo,reg call.hi,reg call.depth]

def result (v : Window) (call : Call) (lo hi : Nat) (data : Storage) (m : Memory) :=
  post v m (args v call) lo hi data

def entry (v : Window) (data : Storage) (c : Call) (t : Bank) :=
  (((v.child data t).set 4 (reg c.lo)).set 5 (reg c.hi)).set 6 (reg c.depth)

def state (v : Window) (data : Storage) (c : Call) (d lo hi : Nat) (t : Bank) :=
  let b := ((((entry v data c t).put 19 0).set 7 none).set 8 none).set 9 none
  ((b.set 10 (reg lo)).set 11 (reg hi)).set 12 (reg d)

def sides (v : Window) (data : Storage) (c : Call) (d lo l r hi : Nat) (t : Bank) :=
  ((state v data c d lo hi t).set 7 (reg l)).set 8 (reg r)

abbrev PC (g : Layout p q) (pol : RunPolicy) := At p pol g.quick.proc 20

/-- An iteration at this depth, with caller arguments held in positions
    0–6 and current range and budget in 10–12. The start bound allows
    insertion to initialize its cursor to the next index. -/
def Loop (g : Layout p q) (pol : RunPolicy) (v : Window) (m : Memory) (d : Nat) :=
  ∀ c lo hi data, v.Valid data → Bounds v lo hi → lo+1 < UInt64.size → ∀ b,
    PC g pol 7 m (state v data c d lo hi b) (result v c lo hi data m)

variable {v : Window} {g : Layout p q} {c : Call} (go : Loop g pol v m d)

theorem Loop.invoke (go : Loop g pol v m d) (ready : v.Valid data) (band : Bounds v lo hi) (safe : lo+1 < UInt64.size) :
    let call : Call := ⟨lo,hi,d⟩
    Produces p pol (Machine.frame g.quick.proc (args v call data)) m (result v call lo hi data m) := by
  let call : Call := ⟨lo,hi,d⟩
  refine beginWorker g.quick_ (s := entry v data call Bank.empty) (n := 20) ?_ (by simp only [args,Window.childArgs,Window.args,Array.toList_append]; rfl)
  refine At.write (g.quick_.site 0) 19 0 rfl ?_
  refine At.write (g.quick_.site 1) 16 lo.toUInt64 rfl ?_
  refine At.write (g.quick_.site 2) 17 hi.toUInt64 rfl ?_
  refine At.write (g.quick_.site 3) 18 d.toUInt64 rfl ?_
  refine At.write (g.quick_.site 4) 10 lo.toUInt64 rfl ?_
  refine At.write (g.quick_.site 5) 11 hi.toUInt64 rfl ?_
  refine At.write (g.quick_.site 6) 12 d.toUInt64 rfl ?_
  exact At.rebase (go call lo hi data ready band safe) rfl

include go in
theorem resume (ready : v.Valid data) (band : Bounds v lo hi) (safe : lo+1 < UInt64.size) (b : Bank) :
    PC g pol 22 m (sides v data c d lo l r hi b) (result v c lo hi data m) := by
  refine At.drop (g.quick_.site 22) l.toUInt64 rfl rfl ?_
  refine At.drop (g.quick_.site 23) r.toUInt64 rfl rfl (At.jump (g.quick_.site 24) ?_)
  exact At.rebase (go _ _ _ _ ready band safe) rfl

theorem refused (g : Layout p q) (ready : v.Valid t) (deny : v.mayRefuse) (edits : Edits lo hi (v.read data) (v.read t))
    (held : Prefix (args v c t) (packed 20 s)) : PC g pol 29 m s (result v c lo hi data m) :=
  At.finish (g.quick_.site 29) (args v c t) held ⟨t,rfl,rfl,ready,fun _ => deny,.refused edits⟩

theorem before (h : PC g pol pc m s (result v c lo hi t m)) (edits : Edits lo hi (v.read data) (v.read t)) :
    PC g pol pc m s (result v c lo hi data m) := by
  apply h.weaken
  rintro ok out u ⟨ys,mem_,fields,live,allow,done⟩
  exact ⟨ys,mem_,fields,live,allow,done.before edits⟩

theorem leaf (g : Layout p q) (a : g.engine.Accepts v) (ready : v.Valid data) (band : Bounds v lo hi)
    (safe : lo+1 < UInt64.size) (b : Bank) :
    PC g pol 25 m (state v data c d lo hi b) (result v c lo hi data m) := by
  obtain ⟨fuel,st,t,ran,live,allow,inserted⟩ := Insertion.pass g.engine a band.order band.limit safe ready false
  refine At.call g.engine.insertion (g.quick_.site 25) (fun b => (b.set 0 (v.root t)).set 9 st.signal) ran rfl (by exact Nat.le_refl 8)
    (restore_pair (by simp) (by simp) rfl) ?_
  cases st with
  | refused => exact refused g live (allow rfl) inserted.edits rfl
  | stopped => have := inserted.stopped rfl; contradiction
  | complete =>
    exact At.finish (g.quick_.site 26) (args v c t) rfl ⟨t,rfl,rfl,live,by simp,inserted.edits,fun _ => inserted.sorted rfl⟩

theorem fallback (g : Layout p q) (a : g.engine.Accepts v) (ready : v.Valid data) (band : Bounds v lo hi) (b : Bank) :
    PC g pol 27 m (state v data c d lo hi b) (result v c lo hi data m) := by
  refine resumeData (w := v) g.heap (g.quick_.site 27) (g.heapRange a band ready) rfl (fun _ => rfl) ?_
  rintro ok t ⟨valid,permit,heap⟩
  cases ok with
  | false => exact refused g valid (permit rfl) heap.edits rfl
  | true => exact At.finish (g.quick_.site 28) (args v c t) rfl ⟨t,rfl,rfl,valid,permit,heap⟩

end Quick

namespace Quick

private def widths (v : Window) (data : Storage) (c : Call) (d lo l r hi : Nat) (t : Bank) :=
  ((sides v data c d lo l r hi t).set 14 (reg (l-lo))).set 15 (reg (hi-r))

variable {v : Window} {g : Layout p q} {c : Call} (go : Loop g pol v m d)
  (s : Split v.order key lo l r hi (v.read data)) (valid : hi ≤ v.n)

include go s valid in
private theorem leftFirstTail (ready : v.Valid t) (initial : ResultRange v.order lo l (v.read data) true (v.read t))
    (safe : r+1 < UInt64.size) (b : Bank) :
    PC g pol 17 m (sides v t c d lo l r hi b) (result v c lo hi data m) := by
  have low := s.start
  have mid := s.middle
  have high := s.stop
  have band : Bounds v r hi := ⟨by omega,by omega⟩
  refine At.write (g.quick_.site 17) 10 r.toUInt64 rfl ?_
  refine At.jump (g.quick_.site 18) ?_
  apply At.weaken (At.rebase (resume (l := l) (r := r) go ready band safe) rfl)
  rintro ok out u ⟨ys,mem_,same,live,allow,done⟩
  exact ⟨ys,mem_,same,live,allow,s.leftFirst initial done⟩

include go s valid in
private theorem leftFirst (ready : v.Valid data) (safe : lo+1 < UInt64.size) (longer : r < hi) (b : Bank) :
    PC g pol 15 m (widths v data c d lo l r hi b) (result v c lo hi data m) := by
  have size := v.sized
  have low := s.start
  have mid := s.middle
  have high := s.stop
  have band : Bounds v lo l := ⟨by omega,by omega⟩
  have next : r+1 < UInt64.size := (by omega)
  refine At.lt (g.quick_.site 15) (i := 1) (j := l-lo) (by decide) (by omega) rfl rfl ?_ ?_
  · intro large
    have call := go.invoke ready band safe
    refine resumeData (w := v) g.quick (g.quick_.site 16) call rfl (fun _ => rfl) ?_
    rintro ok t ⟨live,allow,first⟩
    cases ok with
    | true => exact At.rebase (leftFirstTail go s valid live first next) rfl
    | false => exact refused g live (allow rfl) (first.edits.extend (by omega) (by omega)) rfl
  · intro small
    have first : ResultRange v.order lo l (v.read data) true (v.read data) := .small (by omega)
    exact At.rebase (leftFirstTail go s valid ready first next) rfl

include go s valid in
private theorem rightFirstTail (ready : v.Valid t) (initial : ResultRange v.order r hi (v.read data) true (v.read t))
    (safe : lo+1 < UInt64.size) (b : Bank) :
    PC g pol 21 m (sides v t c d lo l r hi b) (result v c lo hi data m) := by
  have low := s.start
  have mid := s.middle
  have high := s.stop
  have band : Bounds v lo l := ⟨by omega,by omega⟩
  refine At.write (g.quick_.site 21) 11 l.toUInt64 rfl ?_
  apply At.weaken (At.rebase (resume (l := l) (r := r) go ready band safe) rfl)
  rintro ok out u ⟨ys,mem_,same,live,allow,done⟩
  exact ⟨ys,mem_,same,live,allow,s.rightFirst initial done⟩

include go s valid in
private theorem rightFirst (ready : v.Valid data) (safe : lo+1 < UInt64.size) (b : Bank) :
    PC g pol 19 m (widths v data c d lo l r hi b) (result v c lo hi data m) := by
  have size := v.sized
  have low := s.start
  have mid := s.middle
  have high := s.stop
  have band : Bounds v r hi := ⟨by omega,by omega⟩
  have next : lo+1 < UInt64.size := safe
  refine At.lt (g.quick_.site 19) (i := 1) (j := hi-r) (by decide) (by omega) rfl rfl ?_ ?_
  · intro large
    have call := go.invoke ready band ((by omega))
    refine resumeData (w := v) g.quick (g.quick_.site 20) call rfl (fun _ => rfl) ?_
    rintro ok t ⟨live,allow,first⟩
    cases ok with
    | true => exact At.rebase (rightFirstTail go s valid live first next) rfl
    | false => exact refused g live (allow rfl) (first.edits.extend (by omega) (by omega)) rfl
  · intro small
    have first : ResultRange v.order r hi (v.read data) true (v.read data) := .small (by omega)
    exact At.rebase (rightFirstTail go s valid ready first next) rfl

include go s valid in
/-- Recurse on the shorter side, and reuse this frame for the other side. -/
theorem choose (ready : v.Valid data) (safe : lo+1 < UInt64.size) (b : Bank) :
    PC g pol 12 m (sides v data c d lo l r hi b) (result v c lo hi data m) := by
  have size := v.sized
  have low := s.start
  have mid := s.middle
  have high := s.stop
  refine At.compute (g.quick_.site 12) 14 (Library.word_sub low) rfl ?_
  refine At.compute (g.quick_.site 13) 15 (Library.word_sub high) rfl ?_
  refine At.lt (g.quick_.site 14) (i := l-lo) (j := hi-r) (by omega) (by omega) rfl rfl ?_ ?_
  · intro h
    exact leftFirst go s valid ready safe (by omega) b
  · intro _
    exact rightFirst go s valid ready safe b

end Quick

namespace Quick

variable {v : Window} {c : Call} (g : Layout p q) (a : g.engine.Accepts v)

include a in
private theorem divide (go : Loop g pol v m d) (ready : v.Valid data) (band : Bounds v lo hi)
    (nonempty : lo < hi) (safe : lo+1 < UInt64.size) (b : Bank) :
    PC g pol 11 m (state v data c d lo hi b) (result v c lo hi data m) := by
  obtain ⟨fuel,_,_,_,ran,t,bounds,rfl,rfl,rfl,live,edits,split⟩ := Partition.run g.engine a ready band.limit nonempty
  refine At.call g.engine.partition (g.quick_.site 11) (Partition.update v t bounds 7 8) ran rfl (by exact Nat.le_refl 8)
    (restore_three (by simp) (by simp) (by simp) rfl) ?_
  cases bounds with
  | none => exact refused g live split edits rfl
  | some pair =>
    obtain ⟨l,r⟩ := pair
    obtain ⟨pivot,divided⟩ := split
    apply before _ edits
    exact At.rebase (choose go divided band.limit live safe) rfl

include a in
private theorem start (ready : v.Valid data) (band : Bounds v lo hi) (safe : lo+1 < UInt64.size)
    (budget : ∀ b, lo < hi → PC g pol 9 m (state v data c d lo hi b) (result v c lo hi data m)) (b : Bank) :
    PC g pol 7 m (state v data c d lo hi b) (result v c lo hi data m) := by
  refine At.compute (g.quick_.site 7) 13 (Library.word_sub band.order) rfl ?_
  have bound := v.sized
  have hi_ := band.limit
  obtain ⟨fuel,ran⟩ := Credit.threshold (pol := pol) (m := m) (i := hi-lo) g.engine.tuning (by omega)
  refine At.call g.engine.tuning.leaf (g.quick_.site 8) id ran rfl (by exact Nat.le_refl 1) (restore_keep rfl) ?_
  by_cases size : hi-lo ≤ 16
  · rw [decide_eq_true size,if_pos rfl]
    exact At.rebase (leaf g a ready band safe) rfl
  · rw [decide_eq_false size,if_neg (by decide)]
    exact At.rebase (fun b => budget b (by omega)) rfl

include a in
/-- At positive budget every non-small range is partitioned. Both the
    recursive call and the tail loop consume one unit of that budget.
    At zero, the heap establishes the same postcondition. -/
theorem loop (limit : d < UInt64.size) : Loop g pol v m d := by
  induction d with
  | zero =>
    intro c lo hi data ready band safe
    refine start g a ready band safe ?_
    intro b _
    exact At.test (g.quick_.site 9) true rfl (fallback g a ready band b)
  | succ d ih =>
    intro c lo hi data ready band safe
    refine start g a ready band safe ?_
    intro b nonempty
    refine At.zero (g.quick_.site 9) (d+1).toUInt64 rfl ?_ ?_
    · intro eq
      have e := congrArg UInt64.toNat eq
      rw [UInt64.toNat_ofNat_of_lt' limit] at e
      contradiction
    · intro _
      refine At.compute (g.quick_.site 10) 12 (dec d) rfl ?_
      exact At.rebase (divide g a (ih (by omega)) ready band nonempty safe) rfl

include a in
theorem run (limit : d < UInt64.size) (ready : v.Valid data) (band : Bounds v lo hi) (safe : lo+1 < UInt64.size) :
    let c : Call := ⟨lo,hi,d⟩
    Produces p pol (Machine.frame g.quick.proc (args v c data)) m (result v c lo hi data m) :=
  (loop g a limit).invoke ready band safe

end Quick

end Unstable

end ViveProofs.Libraries.Resident
