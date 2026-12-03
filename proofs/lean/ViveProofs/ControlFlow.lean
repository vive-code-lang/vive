-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ControlFlow.Declarations
import ViveProofs.ControlFlow.Patterns
import ViveProofs.ControlFlow.Preparation

/-! Integrity of control destinations from authored labels through
    the checked instruction array. -/
namespace ViveProofs.ControlFlow

open Vive.Core Check

/-- The input of place lowering in a resolved ordinary body has an
    entry, and every jump and both arms of every step land on an
    instruction. Declaration checking supplies all required bounds. -/
theorem before_placement (checked : checkDecl p d concrete = .ok ())
    (leaf : d.nativeLeaf = none) (normal : d.isMethod = false)
    (done : Admission.resolveBody p scope methods d = .ok out) :
    ∃ image code, let r := Admission.resolution p scope image
      r.code = .ok code ∧ Graph code ∧
      PlaceOperands.lower image.places scope r.decl code = (out.decl,out.code) := by
  have start := declared checked leaf normal
  unfold Admission.resolveBody at done
  simp only [leaf,normal,Option.isSome_none,Bool.false_or,Bool.false_eq_true,if_false,pure_bind] at done
  obtain ⟨worker,dispatch,done⟩ := Result.bind_ok done
  obtain ⟨⟨body,names⟩,matched,done⟩ := Result.bind_ok done
  obtain ⟨image,prep,done⟩ := Result.bind_ok done
  obtain ⟨code,resolved,done⟩ := Result.bind_ok done
  have shape := resolution (prepared (patterns (dispatched start dispatch) matched) prep) resolved
  refine ⟨image,code,resolved,shape,?_⟩
  cases Except.ok.inj done
  rfl

end ViveProofs.ControlFlow
