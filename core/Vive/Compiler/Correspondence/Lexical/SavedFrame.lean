-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.WindowPlan
import Vive.Compiler.Correspondence.Lexical.FrameTransfer

/-! A continuation records which argument positions lent a child.
    Restoring that position supplies the original parent descriptor
    before the usual ordered argument writeback. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace FrameTransfer

def recovers (slots : Slots) (args : List Nat) (windows : List CallWindow) (saved : List (Nat × ByteView)) :=
  ∀ ret j, j < args.length → j < ret.size →
    (restoreParents saved ret)[j]? = if Windows.plain windows j then ret[j]? else some slots[args[j]!]!

theorem recovery (r : prepareCall slots args ws = .ok (some (values,parents))) : recovers slots args ws parents := by
  intro ret j fit room
  by_cases direct : Windows.plain ws j
  · rw [if_pos direct]
    exact restoreParents_other parents ret (prepare_plain r direct).2
  rw [if_neg direct]
  obtain ⟨w,hit,here⟩ : ∃ w ∈ ws, w.position = j := by simpa [Windows.plain] using direct
  subst j
  exact restore_window_slot r hit (by simp [fit]) room

def recover (s : State) (args : List Nat) (ws : List CallWindow) (after_ : State) : State :=
  {after_ with bank := Bank.ofFn args.length fun j =>
    if Windows.plain ws j then after_.bank j else s.bank args[j]!}

theorem recovered (ok : ready width q args) (r : recovers slots args ws saved)
    (h : State.Valid s v slots width) (g : State.Valid t v ret q.decl.slots.length) :
    (recover s args ws t).Valid v (restoreParents saved ret) q.decl.slots.length := by
  refine ⟨g.facts,?_,by rw [restoreParents_size,g.size],g.measured⟩
  intro j
  simp only [recover,Bank.ofFn_at]
  by_cases hit : j < args.length
  · have room : j < ret.size := by rw [g.size,ok.2.2]; omega
    rw [if_pos hit,r ret j hit room]
    by_cases direct : Windows.plain ws j
    · rw [if_pos direct,if_pos direct]; exact g.bank j
    rw [if_neg direct,if_neg direct]
    have inside : args[j]! < slots.size := by
      rw [h.size]
      apply ok.1
      simp [hit]
    rw [peek inside]; exact h.bank _
  · rw [if_neg hit]; exact True.intro

end FrameTransfer

end Vive.Compiler.Correspondence.Lexical
