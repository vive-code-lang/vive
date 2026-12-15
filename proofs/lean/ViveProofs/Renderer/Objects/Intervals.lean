-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Public.Admission
import Vive.Core.Native.ObjectC.Validation

namespace ViveProofs.Renderer.Objects.Public
open Vive Core

theorem intervals (q : Proc) (args : C.Objects.Public.Arguments) (raw : Nat → UInt64)
    (supplied : ∀ r ∈ q.args.zipIdx, r.1.live → r.1.ty.intDomain?.isSome → args[r.2]? = some (.number (raw r.2))) :
    C.Objects.Public.inBounds (Native.ObjectC.inputBounds q) args ↔
      ∀ r ∈ q.args.zipIdx, r.1.live → ∀ d ∈ r.1.ty.intDomain?, d.contains (d.rep.decode (raw r.2)) := by
  rw [C.Objects.Public.inBounds,Native.ObjectC.inputBounds,List.all_flatMap,List.all_eq_true]
  apply forall_congr'
  rintro ⟨s,i⟩
  apply imp_congr_right
  intro member
  by_cases live : s.live
  · cases dom : s.ty.intDomain? with
    | none => simp [live,dom]
    | some d =>
      have value : args[i]? = some (.number (raw i)) := supplied (s,i) member live (by simp [dom])
      simp [live,dom,List.all_map,Function.comp_def,value,Native.ObjectC.restricted]
  · simp [live]

end ViveProofs.Renderer.Objects.Public
