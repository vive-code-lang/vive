-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Syntax

/-! A loop transfer must be enclosed by a loop. A successful
    transfer terminates the current block. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

theorem transfer_iff : step c (.transfer t) w out ds ↔ 0 < w.depth ∧ out = (true,w) ∧ ds = [] := by
  obtain ⟨a,z⟩ := out
  constructor
  · intro h; cases h; exact ⟨by assumption,rfl,rfl⟩
  · rintro ⟨b,h,rfl⟩; cases h; exact .transfer b

theorem transfers (ctx : Entry allowed q) :
    Tracks q (world q) (step (config q) (.transfer t)) (action (.transfer t) lead) := by
  by_cases top : q.inside = 0
  · have err : ∃ msg, action (.transfer t) lead q = .error msg q := by
      simp [action,Elaboration.statement,Bind.bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get,top]
      exact ⟨_,rfl⟩
    obtain ⟨_,err⟩ := err
    exact failed err (by simp [transfer_iff,world,top])
  · have ok : action (.transfer t) lead q = .ok true q := by
      simp [action,Elaboration.statement,Elaboration.settled,Bind.bind,EStateM.bind,get,getThe,MonadStateOf.get,
        EStateM.get,pure,EStateM.pure,top,ctx.settled]
      split <;> simp only [EStateM.bind,EStateM.get,EStateM.pure,ctx.settled,↓reduceIte]
    have h := keep ctx.context ok (Change.quiet ctx.context.ready rfl rfl rfl) (fun _ p => p)
    exact h.congr (by simp [Rule.value,transfer_iff,world,Nat.pos_of_ne_zero top])

end ViveProofs.Inference.Bodies.Blocks
