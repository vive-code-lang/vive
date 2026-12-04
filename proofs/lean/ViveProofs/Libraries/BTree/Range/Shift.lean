-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Interval

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

namespace Shift

def code (advance : String) : List Instr :=
  [.step (.cmp .eq (.reg 3) (.reg 4)) 6 1,
   .step (.borrow 6 0 ⟨true,[0]⟩) 2 2,
   .step (.cmp .eq (.reg 5) (.lit 0)) 3 4,
   .step (.call advance [] [6, 1, 5, 3] []) 9 9,
   .step (.call advance [] [6, 2, 5, 4] []) 11 11,
   .ret true,
   .step (.set 3 (.lit 0)) 7 7,
   .step (.set 4 (.lit 0)) 8 8,
   .ret true,
   .step (.endLoans [6]) 10 10,
   .jump 5,
   .step (.endLoans [6]) 12 12,
   .jump 5]

structure Layout (p : Checked) (q : CheckedProc) where
  advance : Target p
  body : Body q (code advance.name) 1
  callee : Side.Layout p advance.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let a ← target p q 3
  return ⟨a,(← body? q (code a.name) 1).down,← Side.inspect p a.proc⟩

def args (v : Arena) (x : Interval) (s : Paths) (b : Bool) :=
  #[ref v.object,some s.front.value,some s.back.value,reg (ticket v x false),reg (ticket v x true),word (dir b)]

def bank (v : Arena) (x : Interval) (s : Paths) (b : Bool) :=
  (((((Bank.empty.set 0 (ref v.object)).set 1 (some s.front.value)).set 2 (some s.back.value)).set 3
    (reg (ticket v x false))).set 4 (reg (ticket v x true))).put 5 (dir b)

def Update (src out : Paths) (x : Interval) (b : Bool) :=
  src.Same out ∧ out.side (!b) = src.side (!b) ∧ (x.length ≤ 1 → out = src)

theorem Update.unchanged (s : Paths) : Update s s x b := ⟨.refl _,rfl,fun _ => rfl⟩

def result (v : Arena) (x : Interval) (s : Paths) (b : Bool) (m : Memory) : Post :=
  fun ok vals mem => ∃ out, ok = true ∧ vals = args v (x.next b) out b ∧ mem = m ∧
    Ready v (x.next b) out ∧ Update s out x b

theorem meeting {v : Arena} {x : Interval} (upper : x.hi ≤ v.n) (live_ : x.live) :
    ticket v x false = ticket v x true ↔ x.lo+1 = x.hi := by
  rw [ticket_eq live_,ticket_eq live_]
  have a := inside (back:=false) upper live_
  have d := inside (back:=true) upper live_
  constructor
  · intro h
    unfold handle at h
    have t := v.unique _ _ a d (Nat.add_right_cancel h)
    change x.lo = x.hi-1 at t
    unfold Interval.live at live_
    omega
  · intro eq; congr 1; simp [Interval.rank,←eq]

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Arena} {x : Interval} {s : Paths}
  (g : Layout p q) (ok : Ready v x s) (live_ : x.live) (b : Bool)
include g ok live_

private theorem proceed (lt : x.lo+1 < x.hi) :
    At p pol q 7 1 m (bank v x s b) (result v x s b m) := by
  let y := x.next b
  have avail := (more x live_ b).2 lt
  have ready := (ok.side live_ b).ready
  rw [past_cut ok.upper live_] at ready
  obtain ⟨_,t,run_,pos,same⟩ := Side.worker (pol:=pol) (m:=m) g.callee v (s.side b) (dir b) _ (ticket v x b) ready
  rw [held (ok.bounds b).2 avail] at run_
  let next := s.set b t
  have worked := ok.update live_ pos
  have effect : Update s next x b := by
    refine ⟨?_,?_,?_⟩
    · cases b
      · exact ⟨same,.refl _⟩
      · exact ⟨.refl _,same⟩
    · cases b <;> rfl
    · intro h; unfold Interval.length at h; omega
  have finished : result v x s b m true (args v y next b) m := ⟨next,rfl,rfl,rfl,worked,effect⟩
  have keep := untouched (v:=v) live_ lt b
  refine At.borrow (g.body.site 1) v.table rfl ?_
  cases b
  · change ticket v (x.next false) true = _ at keep
    refine At.zero (g.body.site 2) 0 rfl (fun _ => ?_) (fun no => (no rfl).elim)
    refine At.call g.advance (g.body.site 3) (fun u => (u.set 1 (some t.value)).set 3 (reg (ticket v y false))) run_ rfl
      (by exact Nat.le_refl 4) (restore_pair (by simp) (by simp) rfl) ?_
    refine At.clear (g.body.site 9) 6 rfl (At.jump (g.body.site 10) ?_)
    refine At.finish (g.body.site 5) (args v y next false) ?_ finished
    unfold args y
    rw [keep]
    rfl
  · change ticket v (x.next true) false = _ at keep
    refine At.zero (g.body.site 2) 1 rfl (fun no => (by contradiction)) (fun _ => ?_)
    refine At.call g.advance (g.body.site 4) (fun u => (u.set 2 (some t.value)).set 4 (reg (ticket v y true))) run_ rfl
      (by exact Nat.le_refl 4) (restore_pair (by simp) (by simp) rfl) ?_
    refine At.clear (g.body.site 11) 6 rfl (At.jump (g.body.site 12) ?_)
    refine At.finish (g.body.site 5) (args v y next true) ?_ finished
    unfold args y
    rw [keep]
    rfl

theorem worker : ∃ cost out, Returns p pol cost (Machine.frame q (args v x s b)) m true (args v (x.next b) out b) m ∧
    Ready v (x.next b) out ∧ Update s out x b := by
  have meet := meeting ok.upper live_
  have low : x.lo < x.hi := live_
  have ran : Produces p pol (Machine.frame q (args v x s b)) m (result v x s b m) := by
    refine Produces.start g.body (n:=7) (s:=bank v x s b) ?_ rfl
    refine Resident.testEq (g.body.site 0) rfl rfl (ticket_fits ok.upper false) (ticket_fits ok.upper true) ?_ ?_
    · intro same
      have eq := meet.1 same
      have end_ : ¬(x.next b).live := by rw [more x live_ b]; omega
      have z : ∀ d, ticket v (x.next b) d = 0 := fun d => by simp [ticket,Interval.pick,end_]
      refine At.write (g.body.site 6) 3 0 rfl (At.write (g.body.site 7) 4 0 rfl ?_)
      refine At.finish (g.body.site 8) (args v (x.next b) s b) ?_ ⟨s,rfl,rfl,rfl,ok.done_ end_ s,.unchanged s⟩
      unfold args
      rw [z,z]
      rfl
    · intro diff
      exact proceed g ok live_ b (by rw [Ne,meet] at diff; omega)
  obtain ⟨cost,_,_,_,run_,out,rfl,rfl,rfl,rest⟩ := ran
  exact ⟨cost,out,run_,rest⟩

end Shift

end Range

end ViveProofs.Libraries.BTree
