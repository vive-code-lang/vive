-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Attempt
import ViveProofs.Scheduling.Admission.Dynamic.External.Watch

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Machine (Frame Continuation Next)
open Provider.Replay (Request request?)
variable {p : Checked} {f : Frame} {pol : RunPolicy} {poll : Poller σ} {x y : Store σ}
open Vive.Compiler.Correspondence.Lexical.SmallStep.Requested (Watcher)

abbrev Wants (σ : Type) := Watcher (Cursor σ)

def during (poll : Poller σ) (w : Wants σ) : Watch σ :=
  ⟨fun _ => False,fun leaf args x => ∃ h, Waits (poll leaf args x.1) x.2.2 h ∧ w leaf args (x.1,x.2.1,h)⟩

theorem asked_iff {x : Physical.Point σ} {watch : Wants σ} :
    Physical.notices p watch x ↔ ∃ q : Request p x.frame, watch q.leaf q.values (store x) := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,site,prep,_,_,found,native,hit⟩
    exact ⟨Request.mk _ _ _ _ _ _ _ _ _ _ site prep found native,hit⟩
  · rintro ⟨q,hit⟩
    exact ⟨_,_,_,_,_,_,_,_,q.site,q.prepared,_,_,q.found,q.native,hit⟩

def RequestAt (p : Checked) (watch : Wants σ) (f : Frame) (x : Store σ) :=
  ∃ q : Request p f, watch q.leaf q.values x

theorem during_iff :
    Physical.Pending p pol (settled poll) (during poll watch) initial_ ↔
      ∃ f ks state, Current p pol poll initial_ f ks state ∧ RequestAt p watch f state := by
  constructor
  · rintro ⟨x,path,(bad|ask)⟩
    · exact bad.2.elim
    obtain ⟨q,h,wait,got⟩ := asked_iff.mp ask
    let s := (x.memory,x.host.1,h)
    exact ⟨x.frame,x.stack,s,⟨x.host.2,path,(queued q).mpr wait⟩,q,got⟩
  · rintro ⟨f,ks,x,⟨h,run,kept⟩,q,raw⟩
    exact ⟨_,run,.inr (asked_iff.mpr ⟨q,x.2.2,(queued q).mp kept,raw⟩)⟩

end ViveProofs.Scheduling.Admission.Dynamic.External
