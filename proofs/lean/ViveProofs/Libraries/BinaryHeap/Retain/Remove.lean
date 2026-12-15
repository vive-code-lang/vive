-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Retain.Cursor

namespace ViveProofs.Libraries.BinaryHeap.Retain

open Vive.Core Reference Library IndexedSort
variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

def removeCode : List Instr :=
  [.step (.unpack 0 [2, 3, 4]) 1 1,
   .step (.cmp .eq (.reg 3) (.lit 0)) 2 4,
   .step (.pack 0 [2, 3, 4]) 3 3,
   .ret false,
   .step (.bin .sub 5 (.reg 3) (.lit 1)) 5 5,
   .step (.len 7 2) 6 6,
   .step (.bin .sub 6 (.reg 7) (.lit 1)) 7 7,
   .step (.cmp .eq (.reg 5) (.reg 6)) 9 8,
   .step (.swap 2 (.reg 5) (.reg 6)) 9 18,
   .step (.take 2 1) 13 10,
   .step (.swap 2 (.reg 5) (.reg 6)) 11 11,
   .step (.pack 0 [2, 3, 4]) 12 12,
   .ret false,
   .step (.cmp .eq (.reg 5) (.reg 6)) 15 14,
   .step (.set 4 (.lit 1)) 15 15,
   .step (.set 3 (.reg 5)) 16 16,
   .step (.pack 0 [2, 3, 4]) 17 17,
   .ret true,
   .step (.pack 0 [2, 3, 4]) 19 19,
   .ret false]

def args (s : State) := #[some s.owner,none]
def outcome (s : State) (on : 0<s.todo) := #[some (s.remove on).owner,some s.item]
def output (s : State) := if h : 0<s.todo then outcome s h else args s
private def active (s : State) (on : 0<s.todo) (b : Bank) :=
  let b := ((b.set 0 none).set 1 none).set 2 (some (.buffer s.cap (s.moved on)))
  ((b.set 4 (some (.word (if s.dirty then 1 else 0)))).set 5 (reg (s.todo-1))).set 6 (reg (s.xs.size-1))

private theorem finish (g : Body q removeCode 6) (s : State) (on : 0<s.todo) :
    ∀ b, At p pol q 8 9 m (active s on b) (Post.exact true (outcome s on) m) := by
  intro b
  let view := active s on b
  have read : liveAt (packed 8 view) 2=.ok (.buffer s.cap (s.moved on)) := rfl
  let b' := (view.set 2 (some (.buffer s.cap (s.moved on).pop))).set 1 (some s.item)
  refine At.advance (g.site 9) (ok:=true) (after:=m) (t:=b') ?_ ?_
  · change runOp pol (packed 8 view) m (.take 2 1)=_
    simp only [take_buffer read,State.back,b',packed_set]
  have := s.live
  have := s.fit
  refine Resident.testEq (g.site 13) (i:=s.todo-1) (j:=s.xs.size-1) rfl rfl (by omega) (by omega) ?_ ?_
  · intro same
    have yes : s.todo=s.xs.size := by omega
    refine At.write (g.site 15) 3 (s.todo-1).toUInt64 rfl ?_
    refine Records.pack (g.site 16) (s.remove on).fields (by simp only [State.fields,State.remove,if_pos yes];rfl) ?_
    exact At.finish (g.site 17) (outcome s on) rfl ⟨rfl,rfl,rfl⟩
  intro diff
  have no : s.todo≠s.xs.size := by omega
  refine At.write (g.site 14) 4 1 rfl ?_
  refine At.write (g.site 15) 3 (s.todo-1).toUInt64 rfl ?_
  refine Records.pack (g.site 16) (s.remove on).fields (by simp only [State.fields,State.remove,if_neg no];rfl) ?_
  exact At.finish (g.site 17) (outcome s on) rfl ⟨rfl,rfl,rfl⟩

theorem remove (g : Body q removeCode 6) (s : State) :
    ∃ n, Returns p pol n (Machine.frame q (args s)) m (pending s) (output s) m := by
  apply Produces.returns
  refine Produces.start g (n:=8) (s:=Bank.empty.set 0 (some s.owner)) ?_ rfl
  refine Records.unpack (g.site 0) s.fields rfl ?_
  have low := s.live
  have hi := s.fit
  refine Resident.testEq (g.site 1) (i:=s.todo) (j:=0) rfl rfl (by omega) (by decide) ?_ ?_
  · intro zero
    rw [show pending s=false by simp [pending,zero],output,dif_neg (by omega)]
    refine Records.pack (g.site 2) s.fields rfl ?_
    exact At.finish (g.site 3) (args s) rfl ⟨rfl,rfl,rfl⟩
  intro available
  have on : 0<s.todo := by omega
  rw [show pending s=true by simp [pending,on],output,dif_pos on]
  refine At.bin (g.site 4) (subtract (show 1≤s.todo by omega)) rfl ?_
  refine At.write (g.site 5) 7 s.xs.size.toUInt64 rfl ?_
  refine At.bin (g.site 6) (subtract (show 1≤s.xs.size by omega)) rfl ?_
  refine Resident.testEq (g.site 7) (i:=s.todo-1) (j:=s.xs.size-1) rfl rfl (by omega) (by omega) ?_ ?_
  · intro same
    have yes : s.todo=s.xs.size := by omega
    exact At.rebase (finish g s on) (by unfold active State.moved; rw [if_pos yes]; rfl)
  intro diff
  have no : s.todo≠s.xs.size := by omega
  refine swap (g.site 8) s.fit (i:=s.todo-1) (j:=s.xs.size-1) (by omega) (by omega) rfl rfl rfl ?_
  exact At.rebase (finish g s on) (by unfold active State.moved; rw [if_neg no]; rfl)

end ViveProofs.Libraries.BinaryHeap.Retain
