-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Prepared.Call
import ViveProofs.CoreSyntax.StorageOp.Prepared.Working
import Vive.Core.Result.Lists

/-! The ordered body pass inherits the lexical inventory of the
    working scope and preserves it through every prepared line. -/
namespace ViveProofs.CoreSyntax.StorageOp.Prepared
open Vive.Core Check.Elaboration
open Result (bind_ok forIn_inv of_mapError)

theorem line (fields : FieldsNamed p.records) (start : Allocated b)
    (hit : prepareLine p scope methods d visible results b pc site = .ok out) :
    Allocated out := by
  unfold prepareLine at hit
  obtain ⟨inv,_,rest⟩ := bind_ok hit
  cases inv with
  | some v =>
    exact call fields start (by simpa only [bind_pure] using rest)
  | none =>
    obtain ⟨_,_,rest⟩ := bind_ok rest
    obtain ⟨⟨state,l⟩,inputs,rest⟩ := bind_ok rest
    have first : Allocated state := by
      apply forIn_inv inputs (fun st => Allocated st.1) start
      intro i _ st _ before step
      obtain ⟨⟨builder,name⟩,lit,done⟩ := bind_ok step
      cases Except.ok.inj done
      exact literal before lit
    obtain ⟨⟨places,site⟩,add,done⟩ := bind_ok rest
    cases Except.ok.inj done
    have placed := operation fields first add
    exact placed

theorem lines (fields : FieldsNamed p.records) (src : Scope (ValueInputs.bodyScope d))
    (hit : prepareLines p scope methods d results = .ok (b,index)) : Allocated b := by
  simp only [prepareLines,Frames.ofBody_eq,foldLines] at hit
  simp only [Std.Range.forIn'_eq_forIn'_range',bind_pure] at hit
  apply Result.forIn'_inv hit (fun st => Allocated st.1) src
  intro pos _ st _ ready step
  obtain ⟨_,run,step⟩ := bind_ok step
  obtain ⟨_,ok,run⟩ := bind_ok run
  cases Except.ok.inj step
  cases Except.ok.inj run
  have kept := line fields ready (of_mapError ok)
  simpa only [Allocated,Builder.schedule_frame] using kept

end ViveProofs.CoreSyntax.StorageOp.Prepared
