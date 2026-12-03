-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Workers.Partition
import ViveProofs.Libraries.IndexedSort.Workers.Segments

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

section

theorem restore_pair {s : Bank} {args : List Nat} (a : i ∈ args) (b : j ∈ args)
    (received : (args.map fun k => (packed n ((s.set i first).set j second))[k]!).toArray = fields) :
    restoreArgs (moveArgs (packed n s) args) args fields = packed n ((s.set i first).set j second) :=
  restore_bank received fun k absent => by
    have left : i ≠ k := fun eq => absent (eq ▸ a)
    have right : j ≠ k := fun eq => absent (eq ▸ b)
    simp [Bank.set,left,right]

namespace Quick

structure Call where
  lo : Nat
  hi : Nat
  depth : Nat

def args (v : View α) (call : Call) : Slots := #[v.slot,reg (v.pos call.lo),reg (v.pos call.hi),reg call.depth]

def result (v : View α) (call : Call) (lo hi : Nat) (m : Memory) :=
  v.exit (args v call) (ResultRange v.order lo hi (v.read m))

def entry (v : View α) (c : Call) (t : Bank) :=
  (((t.set 0 v.slot).set 1 (reg (v.pos c.lo))).set 2 (reg (v.pos c.hi))).set 3 (reg c.depth)

def state (v : View α) (c : Call) (d lo hi : Nat) (t : Bank) :=
  let b := ((((entry v c t).put 16 0).set 4 none).set 5 none).set 6 none
  ((b.set 7 (reg (v.pos lo))).set 8 (reg (v.pos hi))).set 9 (reg d)

def sides (v : View α) (c : Call) (d lo l r hi : Nat) (t : Bank) :=
  ((state v c d lo hi t).set 4 (reg (v.pos l))).set 5 (reg (v.pos r))

abbrev PC (g : Kernel p q) (pol : RunPolicy) := At p pol g.h.quick.proc 17

/-- An iteration at this depth, with caller arguments held in positions
    0–3 and current range and budget in 7–9. The start bound allows
    insertion to initialize its cursor to the next index. -/
def Loop (g : Kernel p q) (pol : RunPolicy) (v : View α) (d : Nat) :=
  ∀ c lo hi m, v.ready m → Band v lo hi → v.pos (lo+1) < UInt64.size → ∀ b,
    PC g pol 7 m (state v c d lo hi b) (result v c lo hi m)

variable {v : View α} {g : Kernel p q} {c : Call} (go : Loop g pol v d)

theorem Loop.invoke (go : Loop g pol v d) (ready : v.ready m) (band : Band v lo hi) (safe : v.pos (lo+1) < UInt64.size) :
    let call : Call := ⟨lo,hi,d⟩
    Produces p pol (Machine.frame g.h.quick.proc (args v call)) m (result v call lo hi m) := by
  let call : Call := ⟨lo,hi,d⟩
  refine Produces.start g.quick (s := entry v call Bank.empty) (n := 17) ?_ rfl
  refine At.write (g.quick.site 0) 16 0 rfl ?_
  refine At.write (g.quick.site 1) 13 (v.pos lo).toUInt64 rfl ?_
  refine At.write (g.quick.site 2) 14 (v.pos hi).toUInt64 rfl ?_
  refine At.write (g.quick.site 3) 15 d.toUInt64 rfl ?_
  refine At.write (g.quick.site 4) 7 (v.pos lo).toUInt64 rfl ?_
  refine At.write (g.quick.site 5) 8 (v.pos hi).toUInt64 rfl ?_
  refine At.write (g.quick.site 6) 9 d.toUInt64 rfl ?_
  exact At.rebase (go call lo hi m ready band safe) rfl

include go in
theorem resume (ready : v.ready m) (band : Band v lo hi) (safe : v.pos (lo+1) < UInt64.size) (b : Bank) :
    PC g pol 22 m (sides v c d lo l r hi b) (result v c lo hi m) := by
  refine At.drop (g.quick.site 22) (v.pos l).toUInt64 rfl rfl ?_
  refine At.drop (g.quick.site 23) (v.pos r).toUInt64 rfl rfl (At.jump (g.quick.site 24) ?_)
  exact At.rebase (go _ _ _ _ ready band safe) rfl

theorem refused (g : Kernel p q) (ready : v.ready t) (deny : v.mayRefuse) (edits : Edits lo hi (v.read m) (v.read t))
    (held : Prefix (args v c) (packed 17 s)) : PC g pol 29 t s (result v c lo hi m) :=
  At.finish (g.quick.site 29) (args v c) held ⟨rfl,ready,fun _ => deny,.refused edits⟩

theorem before (h : PC g pol pc t s (result v c lo hi t)) (edits : Edits lo hi (v.read m) (v.read t)) :
    PC g pol pc t s (result v c lo hi m) := by
  apply h.weaken
  rintro ok out u ⟨fields,live,allow,done⟩
  exact ⟨fields,live,allow,done.before edits⟩

theorem leaf (g : Kernel p q) (a : Access p pol g.h v) (ready : v.ready m) (band : Band v lo hi)
    (safe : v.pos (lo+1) < UInt64.size) (b : Bank) :
    PC g pol 25 m (state v c d lo hi b) (result v c lo hi m) := by
  obtain ⟨fuel,st,t,ran,live,allow,inserted⟩ := g.insertRange a band ready safe false
  refine At.call g.h.insertion (g.quick.site 25) (·.set 6 st.signal) ran rfl (by exact Nat.le_refl 5)
    (restore_set (by simp) rfl) ?_
  cases st with
  | refused => exact refused g live (allow rfl) inserted.edits rfl
  | stopped => have := inserted.stopped rfl; contradiction
  | complete =>
    exact At.finish (g.quick.site 26) (args v c) rfl ⟨rfl,live,by simp,inserted.edits,fun _ => inserted.sorted rfl⟩

theorem fallback (g : Kernel p q) (a : Access p pol g.h v) (ready : v.ready m) (band : Band v lo hi) (b : Bank) :
    PC g pol 27 m (state v c d lo hi b) (result v c lo hi m) := by
  refine At.resume g.h.heap (g.quick.site 27) (g.heapRange a band ready) rfl ?_
  intro ok t valid permit heap
  cases ok with
  | false => exact refused g valid (permit rfl) heap.edits rfl
  | true => exact At.finish (g.quick.site 28) (args v c) rfl ⟨rfl,valid,permit,heap⟩

end Quick

end

namespace Quick

private def widths (v : View α) (c : Call) (d lo l r hi : Nat) (t : Bank) :=
  ((sides v c d lo l r hi t).set 11 (reg (l-lo))).set 12 (reg (hi-r))

variable {v : View α} {g : Kernel p q} {c : Call} (go : Loop g pol v d)
  (s : Split v.order key lo l r hi (v.read m)) (valid : hi ≤ v.n)

include go s valid in
private theorem leftFirstTail (ready : v.ready t) (initial : ResultRange v.order lo l (v.read m) true (v.read t))
    (safe : v.pos (r+1) < UInt64.size) (b : Bank) :
    PC g pol 17 t (sides v c d lo l r hi b) (result v c lo hi m) := by
  have low := s.start
  have mid := s.middle
  have high := s.stop
  have band : Band v r hi := ⟨by omega,by omega⟩
  refine At.write (g.quick.site 17) 7 (v.pos r).toUInt64 rfl ?_
  refine At.jump (g.quick.site 18) ?_
  apply At.weaken (At.rebase (resume (l := l) (r := r) go ready band safe) rfl)
  rintro ok out u ⟨same,live,allow,done⟩
  exact ⟨same,live,allow,s.leftFirst initial done⟩

include go s valid in
private theorem leftFirst (ready : v.ready m) (safe : v.pos (lo+1) < UInt64.size) (longer : r < hi) (b : Bank) :
    PC g pol 15 m (widths v c d lo l r hi b) (result v c lo hi m) := by
  have size := v.sized
  have low := s.start
  have mid := s.middle
  have high := s.stop
  have band : Band v lo l := ⟨by omega,by omega⟩
  have next : v.pos (r+1) < UInt64.size := v.bound (by omega)
  refine At.lt (g.quick.site 15) (i := 1) (j := l-lo) (by decide) (by omega) rfl rfl ?_ ?_
  · intro large
    have call := go.invoke ready band safe
    refine At.resume g.h.quick (g.quick.site 16) call rfl ?_
    intro ok t live allow first
    cases ok with
    | true => exact At.rebase (leftFirstTail go s valid live first next) rfl
    | false => exact refused g live (allow rfl) (first.edits.extend (by omega) (by omega)) rfl
  · intro small
    have first : ResultRange v.order lo l (v.read m) true (v.read m) := .small (by omega)
    exact At.rebase (leftFirstTail go s valid ready first next) rfl

include go s valid in
private theorem rightFirstTail (ready : v.ready t) (initial : ResultRange v.order r hi (v.read m) true (v.read t))
    (safe : v.pos (lo+1) < UInt64.size) (b : Bank) :
    PC g pol 21 t (sides v c d lo l r hi b) (result v c lo hi m) := by
  have low := s.start
  have mid := s.middle
  have high := s.stop
  have band : Band v lo l := ⟨by omega,by omega⟩
  refine At.write (g.quick.site 21) 8 (v.pos l).toUInt64 rfl ?_
  apply At.weaken (At.rebase (resume (l := l) (r := r) go ready band safe) rfl)
  rintro ok out u ⟨same,live,allow,done⟩
  exact ⟨same,live,allow,s.rightFirst initial done⟩

include go s valid in
private theorem rightFirst (ready : v.ready m) (safe : v.pos (lo+1) < UInt64.size) (b : Bank) :
    PC g pol 19 m (widths v c d lo l r hi b) (result v c lo hi m) := by
  have size := v.sized
  have low := s.start
  have mid := s.middle
  have high := s.stop
  have band : Band v r hi := ⟨by omega,by omega⟩
  have next : v.pos (lo+1) < UInt64.size := safe
  refine At.lt (g.quick.site 19) (i := 1) (j := hi-r) (by decide) (by omega) rfl rfl ?_ ?_
  · intro large
    have call := go.invoke ready band (v.bound (by omega))
    refine At.resume g.h.quick (g.quick.site 20) call rfl ?_
    intro ok t live allow first
    cases ok with
    | true => exact At.rebase (rightFirstTail go s valid live first next) rfl
    | false => exact refused g live (allow rfl) (first.edits.extend (by omega) (by omega)) rfl
  · intro small
    have first : ResultRange v.order r hi (v.read m) true (v.read m) := .small (by omega)
    exact At.rebase (rightFirstTail go s valid ready first next) rfl

include go s valid in
/-- Recurse on the shorter side, and reuse this frame for the other side. -/
theorem choose (ready : v.ready m) (safe : v.pos (lo+1) < UInt64.size) (b : Bank) :
    PC g pol 12 m (sides v c d lo l r hi b) (result v c lo hi m) := by
  have size := v.sized
  have low := s.start
  have mid := s.middle
  have high := s.stop
  refine At.compute (g.quick.site 12) 11 (v.span low) rfl ?_
  refine At.compute (g.quick.site 13) 12 (v.span high) rfl ?_
  refine At.lt (g.quick.site 14) (i := l-lo) (j := hi-r) (by omega) (by omega) rfl rfl ?_ ?_
  · intro h
    exact leftFirst go s valid ready safe (by omega) b
  · intro _
    exact rightFirst go s valid ready safe b

end Quick

namespace Quick

variable {v : View α} {c : Call} (g : Kernel p q) (a : Access p pol g.h v)

include a in
private theorem divide (go : Loop g pol v d) (ready : v.ready m) (band : Band v lo hi)
    (nonempty : lo < hi) (safe : v.pos (lo+1) < UInt64.size) (b : Bank) :
    PC g pol 11 m (state v c d lo hi b) (result v c lo hi m) := by
  obtain ⟨fuel,_,_,t,ran,pivot,_,bounds,rfl,rfl,live,edits,split⟩ := Partition.run g a ready band.limit nonempty
  let update (s : Bank) := (s.set 4 (bounds.bind fun lr => reg (v.pos lr.1))).set 5 (bounds.bind fun lr => reg (v.pos lr.2))
  refine At.call g.h.partition (g.quick.site 11) update ran rfl (by exact Nat.le_refl 5)
    (restore_pair (by simp) (by simp) rfl) ?_
  cases bounds with
  | none => exact refused g live split edits rfl
  | some pair =>
    obtain ⟨l,r⟩ := pair
    exact before (choose go split band.limit live safe b) edits

include a in
private theorem start (ready : v.ready m) (band : Band v lo hi) (safe : v.pos (lo+1) < UInt64.size)
    (budget : ∀ b, lo < hi → PC g pol 9 m (state v c d lo hi b) (result v c lo hi m)) (b : Bank) :
    PC g pol 7 m (state v c d lo hi b) (result v c lo hi m) := by
  refine At.compute (g.quick.site 7) 10 (v.span band.order) rfl ?_
  have bound := v.sized
  have hi_ := band.limit
  obtain ⟨fuel,ran⟩ := Credit.small (pol := pol) (m := m) (i := hi-lo) g (by omega)
  refine At.call g.h.leaf (g.quick.site 8) id ran rfl (by exact Nat.le_refl 1) (restore_keep rfl) ?_
  by_cases size : hi-lo ≤ 16
  · rw [decide_eq_true size,if_pos rfl]
    exact At.rebase (leaf g a ready band safe) rfl
  · rw [decide_eq_false size,if_neg (by decide)]
    exact At.rebase (fun b => budget b (by omega)) rfl

include a in
/-- At positive budget every non-small range is partitioned. Both the
    recursive call and the tail loop consume one unit of that budget.
    At zero, the heap establishes the same postcondition. -/
theorem loop (limit : d < UInt64.size) : Loop g pol v d := by
  induction d with
  | zero =>
    intro c lo hi m ready band safe
    refine start g a ready band safe ?_
    intro b _
    exact At.test (g.quick.site 9) true rfl (fallback g a ready band b)
  | succ d ih =>
    intro c lo hi m ready band safe
    refine start g a ready band safe ?_
    intro b nonempty
    refine At.zero (g.quick.site 9) (d+1).toUInt64 rfl ?_ ?_
    · intro eq
      have e := congrArg UInt64.toNat eq
      rw [UInt64.toNat_ofNat_of_lt' limit] at e
      contradiction
    · intro _
      refine At.compute (g.quick.site 10) 9 (dec d) rfl ?_
      exact At.rebase (divide g a (ih (by omega)) ready band nonempty safe) rfl

include a in
theorem run (limit : d < UInt64.size) (ready : v.ready m) (band : Band v lo hi) (safe : v.pos (lo+1) < UInt64.size) :
    let c : Call := ⟨lo,hi,d⟩
    Produces p pol (Machine.frame g.h.quick.proc (args v c)) m (result v c lo hi m) :=
  (loop g a limit).invoke ready band safe

end Quick

end ViveProofs.Libraries.IndexedSort
