-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Active

/-! Match the production reader to the subset for a catalog
    section. An unrelated opcode is excluded by the section
    hypothesis. Selected cases share opcode and operand splits. -/
namespace ViveProofs.CoreSyntax.StorageOp

def Tagged (c : Section) (ws : List String) := ∃ key args, ws = key::args ∧ Active c key

theorem Cases.avoids {known : String → Prop} (h : known k) (no : ¬ known n) : k ≠ n :=
  fun e => no (e ▸ h)

macro "select_cases " spec:ident " via " cases:ident " with " hyp:ident " on " k:ident : tactic =>
  `(tactic|
    (conv => lhs; lhs; expose_reader
     delta $spec
     delta $cases
     dsimp only
     repeat' first
       | (apply Cases.tag <;> intro c <;> try subst $k)
       | rw [dif_neg (Cases.avoids $hyp (by decide))]
     all_goals repeat' (apply Cases.args <;> try (intro hd rest))))

theorem malformed_iff : Vive.Core.Check.malformedInstruction ws = .ok op ↔ False :=
  iff_false_intro (by intro h; cases h)

macro "inline_cases " spec:ident " via " cases:ident " with " hyp:ident " on " k:ident : tactic =>
  `(tactic|
    (rw [Active.ordinary $hyp]
     simp only [Vive.Core.Check.resolveOrdinaryOp, List.headD_cons, Active.group $hyp (by simp [sections, moreOps]),
       wordOps, dataOps, byteOps, arrayOps, referenceOps, bufferOps]
     select_cases $spec via $cases with $hyp on $k
     all_goals try simp only [Deferred.key_refused (Active.excluded $hyp),
       Deferred.word_refused (Active.excluded $hyp), malformed_iff]))

macro "opcode_cases " spec:ident " via " cases:ident " on " k:ident : tactic =>
  `(tactic|
    (delta $spec
     delta $cases
     dsimp only
     repeat' (apply Cases.branch <;> intro c <;> try subst $k)))

macro "prove_tagged " spec:ident " via " cases:ident " with " hyp:ident " on " ws:ident : tactic =>
  `(tactic|
    (rcases ($ws:ident) with _ | ⟨key,args⟩
     · cases ($hyp:ident)
     refine ⟨key,args,rfl,?_⟩
     revert $hyp
     opcode_cases $spec via $cases on key
     all_goals intro hit
     all_goals first | decide | exact False.elim hit))

theorem Cases.operands {xs : List String} {goal base : Prop} {next : String → List String → Prop} :
    (List.casesOn (motive := fun _ => Prop) xs base next → goal) ↔
      (xs = [] → base → goal) ∧ (∀ h t, xs = h::t → next h t → goal) := by
  constructor
  · exact fun apply_ => ⟨fun eq => by subst xs; exact apply_,fun _ _ eq => by subst xs; exact apply_⟩
  · rintro ⟨a,b⟩; cases xs <;> first | exact a rfl | exact b _ _ rfl

macro "form_cases " spec:ident " via " cases:ident " on " ws:ident " as " h:ident : tactic =>
  `(tactic|
    (rcases ($ws:ident) with _ | ⟨k,t⟩
     · exact False.elim
     opcode_cases $spec via $cases on k
     all_goals repeat' first
       | exact False.elim
       | (rw [Cases.operands]
          constructor
          case' left => intro eq; subst_vars
          case' right => intro v vs eq; subst_vars)
     all_goals intro $h:ident
     all_goals apply form_of_operands))

end ViveProofs.CoreSyntax.StorageOp
