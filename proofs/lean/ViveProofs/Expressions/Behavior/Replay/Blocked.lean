-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Behavior.Replay.Prepared

/-! The recorded history identifies the next prepared request,
    even across different stateful providers. A blocked point
    remains blocked exactly while that request is unanswered. -/
namespace ViveProofs.Expressions.Behavior
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical.SmallStep.Requested (Watcher Pending)
open Region.Reference (World)
open History (Journal Receipt)

namespace Replay
variable {o u : Provider.Oracle σ} {w z v : World σ} {ports : Interface α}

theorem request_unique (a : reference g policy o q ports w (.at_ log (.request key xs) z))
    (b : reference g policy u q ports w (.at_ log (.request leaf ys) v)) : key = leaf ∧ xs = ys ∧ z = v := by
  obtain ⟨f,ks,h,first⟩ := asked.mp a
  obtain ⟨t,ls,k,second⟩ := asked.mp b
  obtain ⟨rfl,_,mem,host⟩ := terminal (o := only log) single (path replayed h List.prefix_rfl)
    (path replayed k List.prefix_rfl) first.end_ second.end_
  obtain ⟨left,right⟩ := first.unique second
  exact ⟨left,right,Prod.ext mem (Prod.mk.inj host).1⟩

def Unanswered (trace : Observation α σ → Prop) (u : Provider.Oracle σ) (log : Log σ) (z : World σ) :=
  ∀ key args, trace (.at_ log (.request key args) z) → Missing u key args z

theorem closed (stop : reference g policy u q ports w (.at_ log .blocked z)) :
    Unanswered (reference g policy o q ports w) u log z := by
  obtain ⟨f,ks,h,end_⟩ := waiting.mp stop
  intro key args seen
  obtain ⟨t,ls,k,call⟩ := asked.mp seen
  obtain ⟨rfl,rfl,_⟩ := terminal (o := only log) single (path replayed h List.prefix_rfl)
    (path replayed k List.prefix_rfl) (blocked end_) call.end_
  exact unanswered.mp (call.missing.mp end_)

theorem stays (stop : reference g policy o q ports w (.at_ log .blocked z)) (has : Offers u log)
    (no : Unanswered (reference g policy o q ports w) u log z) : reference g policy u q ports w (.at_ log .blocked z) := by
  obtain ⟨f,ks,h,wait⟩ := waiting.mp stop
  refine waiting.mpr ⟨f,ks,path (supplies has) h List.prefix_rfl,?_⟩
  intro _ _ go
  cases go with
  | ordinary ran => exact wait (.ordinary ran)
  | foreign call =>
    cases call with
    | dispatch at_ pre find leaf r =>
      have prep : Prepared g f _ _ := ⟨_,_,_,_,_,_,_,_,at_,pre,find,leaf⟩
      exact no _ _ (asked.mpr ⟨f,ks,h,prep⟩) _ _ r.1

end Replay

end ViveProofs.Expressions.Behavior
