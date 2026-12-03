-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Attempt
import Vive.Core.Reference.Library.Dialogue.Log

/-! The exact external request log of a stuttering retry. Each refusal
    feeds the same arguments to the next call. The final entry records
    the provider's selected status and returned slots. -/
namespace Vive.Core.Reference.Library.Transfer

open Provider Dialogue
variable {oracle : Oracle σ} {retry : Bool}

def transcript (symbol : String) (args : Slots) (n : Nat) (out : Effect) : List Exchange :=
  List.replicate n ⟨.external symbol,args,false,args⟩ ++ [⟨.external symbol,args,out.ok,out.slots⟩]

def Stable (oracle : Oracle σ) (retry : Bool) (sym : String) (args : Slots) :=
  ∀ m h out k, oracle (.external sym) args m h out k → retry → out.ok = false → out.slots = args

private theorem recorded (stable : Stable oracle retry sym args)
    (t : Attempt (recording oracle emitted) retry (.external sym) args m before n out after) :
    Attempt oracle retry (.external sym) args m before.1 n out after.1 ∧
      after.2 = before.2 ++ transcript sym args n out := by
  induction t with
  | stop reply term => exact ⟨.stop reply.1 term,reply.2⟩
  | again retry_ reply no _ ih =>
    refine ⟨.again retry_ reply.1 no ih.1,?_⟩
    rw [ih.2,reply.2]
    simp only [emitted,no,stable _ _ _ _ reply.1 retry_ no,transcript,List.replicate_succ,List.append_assoc]
    rfl

private theorem log (t : Attempt oracle retry (.external sym) args m h n out k) (xs : List Exchange) :
    ∃ ys, Attempt (recording oracle emitted) retry (.external sym) args m (h,xs) n out (k,ys) := by
  induction t generalizing xs with
  | @stop m h out k reply term => exact ⟨xs ++ emitted (.external sym) args m h out k,.stop ⟨reply,rfl⟩ term⟩
  | @again m h failed mid n out k retry_ reply no _ ih =>
    let ys := xs ++ emitted (.external sym) args m h failed mid
    obtain ⟨last,t⟩ := ih ys
    exact ⟨last,.again retry_ ⟨reply,rfl⟩ no t⟩

theorem transcript_iff (stable : Stable oracle retry sym args) :
    Attempt (recording oracle emitted) retry (.external sym) args m (h,xs) n out (k,ys) ↔
      Attempt oracle retry (.external sym) args m h n out k ∧ ys = xs ++ transcript sym args n out := by
  refine ⟨recorded stable,?_⟩
  rintro ⟨t,rfl⟩
  obtain ⟨last,seen⟩ := log t xs
  have eq : last = xs ++ transcript sym args n out := (recorded stable seen).2
  rwa [eq] at seen

end Vive.Core.Reference.Library.Transfer
