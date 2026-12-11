-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Active

/-! Match a selected reader to its independent meaning by splitting
    opcodes and operands together. -/
namespace ViveProofs.CoreSyntax.StorageOp

def Tagged (c : Section) (ws : List String) := ∃ key args, ws = key::args ∧ Active c key

theorem malformed_iff : Vive.Core.Check.malformedInstruction ws = .ok op ↔ False :=
  iff_false_intro (by intro h; cases h)

macro "inline_cases " hyp:ident " on " k:ident : tactic =>
  `(tactic|
    (rw [Active.ordinary $hyp]
     simp only [Vive.Core.Check.resolveOrdinaryOp, List.headD_cons, Active.group $hyp (by simp [sections, moreOps]),
       wordOps, dataOps, byteOps, arrayOps, referenceOps, bufferOps]
     select_cases $k
     all_goals try simp only [Deferred.key_refused (Active.excluded $hyp),
       Deferred.word_refused (Active.excluded $hyp), malformed_iff]))

theorem Cases.operands {xs : List String} {goal base : Prop} {next : String → List String → Prop} :
    (List.casesOn (motive := fun _ => Prop) xs base next → goal) ↔
      (xs = [] → base → goal) ∧ (∀ h t, xs = h::t → next h t → goal) := by
  constructor
  · exact fun apply_ => ⟨fun eq => by subst xs; exact apply_,fun _ _ eq => by subst xs; exact apply_⟩
  · rintro ⟨a,b⟩; cases xs <;> first | exact a rfl | exact b _ _ rfl

macro "form_cases " spec:ident " in " group:ident " on " ws:ident " as " h:ident : tactic =>
  `(tactic|
    (have domain : [$group] ⊆ sections := by simp [sections,moreOps]
     rcases ($ws:ident) with _ | ⟨k,t⟩
     · exact False.elim
     opcode_cases $spec on k
     all_goals repeat' first
       | exact False.elim
       | (rw [Cases.operands]
          constructor
          case' left => intro eq; subst_vars
          case' right => intro v vs eq; subst_vars)
     all_goals intro $h:ident
     all_goals apply form_of_operands domain))

end ViveProofs.CoreSyntax.StorageOp
