-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Scalars
import ViveProofs.Renderer.Views.Loans
import Vive.Core.Reference.Typing.Code

/-! Concrete source headers and typing supply dispatch for local calls.
    The worker image validates transfers on the retained paths. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {pc : Nat}

theorem source (f : Member p texts) : p.procs.find? (·.decl.name == f.key.1) = some f.proc := by
  simpa using f.found

theorem primitiveAtom {f : Member p texts} {plan : AccessPlan p root f.proc} (rule : Primitive mode f plan pc loc (.step op y n) b) : atom op := by
  cases rule with
  | plain h => exact atomic h
  | access h => exact byteAtom h.1
  | field h => obtain ⟨_,_,spec,_⟩ := h; exact packedAtom spec
  | scalar h => exact scalarAtom h

theorem flaggedAtom {f : Member p texts} {plan : AccessPlan p root f.proc} (rule : ViewC.Hoisted.Form f plan pc loc op y n b) : atom op := by
  cases rule with
  | octet _ ok _ => exact byteAtom (ok.2.2 false)
  | field _ ok _ => exact packedAtom (ok.2 false)

private theorem resolveCall {f : Member p texts}
    (rule : Rule root all f pc loc (.step (.call name ts args ws) y n) b) :
    ∃ child ∈ all, child.key.1 = name ∧ ts = [] := by
  cases rule with
  | localStep _ h =>
    cases h with
    | iteration h => cases h
    | reload r => have := scalarAtom r.effect; contradiction
    | cached _ h | primitive h => have := primitiveAtom h; contradiction
  | flagged _ h => have := flaggedAtom h; contradiction
  | compound _ h => contradiction
  | loan h => have := Loans.atomic h; contradiction
  | call f mem path => exact ⟨f,mem,rfl,rfl⟩

theorem concrete (im : Image p root sym unit cfg extraRule) (typed : Typing.WellTyped p root notes) :
    Typed.Instantiated p root notes := by
  refine Typed.Monomorphic.instantiated ?_ typed
  intro q hit
  exact List.isEmpty_iff.mp ((Bool.and_eq_true_iff.mp (List.all_eq_true.mp im.headers q hit)).1)

theorem dispatch (im : Image p root sym unit cfg extraRule) (typed : Typing.WellTyped p root notes) :
    Typed.Dispatch p root notes := by
  apply Typed.MethodArity.dispatch _ typed (concrete im typed)
  intro q hit local_ method
  have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp im.headers q hit)).2
  simp [local_,method] at ok

end ViveProofs.Renderer.Views.Group
