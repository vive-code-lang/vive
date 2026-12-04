-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Behavior.Replay.Log
import ViveProofs.Expressions.Behavior.Replay.Terminal
import Vive.Core.Reference.Provider.Interruption.Reply

/-! Replaying only the receipts in a finite log makes the
    next prepared call deterministic. Completing the log
    disables further native calls. -/
namespace ViveProofs.Expressions.Behavior
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical.SmallStep.Requested (Watcher Pending)
open Region.Reference (World)
open History (Journal Receipt)

namespace Replay
variable {o : Provider.Oracle σ}

def only (log : Log σ) : Provider.Oracle (σ × Log σ) := fun key xs m a out b =>
  b.2 = a.2 ++ contents key xs m a.1 out b.1 ∧ b.2 <+: log

theorem replayed : Accepts o (only xs) xs := fun h inc => ⟨h.2,inc⟩

private theorem agreed {s : List α} (h : (s ++ [x]) <+: xs) (k : (s ++ [y]) <+: xs) : x = y := by
  obtain ⟨us,a⟩ := h
  obtain ⟨vs,b⟩ := k
  have eq := a.trans b.symm
  simp only [List.append_assoc,List.singleton_append] at eq
  exact (List.cons.inj (List.append_cancel_left eq)).1

theorem single : Provider.Functional (only (σ := σ) log) := by
  rintro key xs m a x y ⟨b,i⟩ ⟨c,j⟩ ⟨first,left⟩ ⟨second,right⟩
  dsimp only at first second left right
  rw [first] at left
  rw [second] at right
  have e := agreed left right
  obtain ⟨rfl,rfl⟩ : x = y ∧ b = c := ⟨congrArg (fun v : Receipt σ => v.call.reply) e,congrArg Receipt.next e⟩
  exact ⟨rfl,congrArg (Prod.mk b) (first.trans second.symm)⟩

theorem exhausted : ¬only log key args m (v,log) out u := by
  rintro ⟨eq,le⟩
  have := le.length_le
  simp [eq,contents] at this
  omega

theorem blocked (wait : Provider.Blocked g policy (logging o) f ks m (v,log)) : Provider.Blocked g policy (only log) f ks m (v,log) := by
  intro _ _ go
  cases go with
  | ordinary h => exact wait (.ordinary h)
  | foreign call =>
    cases call with
    | dispatch _ _ _ _ reply => exact exhausted reply

end Replay

end ViveProofs.Expressions.Behavior
