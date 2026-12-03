-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Computation

/-! Successful sequencing splits its ordered request log between
    the first computation and its continuation. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Computation

theorem run_bind (m : Computation α) (k : α → Computation β) :
    (m.bind k).Run tr y ↔ ∃ x before after_, m.Run before x ∧ (k x).Run after_ y ∧ tr = before ++ after_ := by
  constructor
  · induction m generalizing tr with
    | done a => intro h; exact ⟨a,[],tr,.done,h,rfl⟩
    | early _ => intro h; cases h
    | ask n args f ih =>
      intro h
      cases h with
      | ask r =>
        obtain ⟨x,l,tail,u,v,rfl⟩ := ih _ r
        exact ⟨x,_::l,tail,.ask u,v,rfl⟩
  · rintro ⟨_,_,_,a,b,rfl⟩; exact a.bind b

theorem run_thenSome (m : Computation (Option α)) (k : α → Computation (Option β)) :
    (m.thenSome k).Run tr (some y) ↔
      ∃ x before after_, m.Run before (some x) ∧ (k x).Run after_ (some y) ∧ tr = before ++ after_ := by
  rw [thenSome,run_bind]
  constructor
  · rintro ⟨_|x,_,_,first,next,eq⟩
    · cases next
    · exact ⟨x,_,_,first,next,eq⟩
  · rintro ⟨x,_,_,first,next,eq⟩; exact ⟨some x,_,_,first,next,eq⟩

def lift (m : Computation α) := m.bind fun x => .done (some x)

@[simp] theorem run_lift (m : Computation α) : m.lift.Run log (some x) ↔ m.Run log x := by
  simp [lift,run_bind,and_assoc]

end Computation

end Vive.Compiler.Correspondence.Lexical
