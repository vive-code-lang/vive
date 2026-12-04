-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Scalars
import ViveProofs.Renderer.Views.Loans

/-! Every reachable typed procedure belongs to the checked group.
    Calls resolve to ordinary workers with concrete signatures. -/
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

theorem callee (im : Image p root sym unit cfg) (caller : f ∈ im.all)
    (hit : f.proc.code[pc]? = some (.step (.call name ts args ws) y n)) :
    ∃ child ∈ im.all, child.key.1 = name ∧ ts = [] := by
  obtain ⟨_,_,rule⟩ := im.call caller hit
  cases rule with
  | iteration h => cases h
  | flagged _ h => have := flaggedAtom h; contradiction
  | cached _ _ h | primitive _ h => have := primitiveAtom h; contradiction
  | reload r => have := scalarAtom r.effect; contradiction
  | loan h => have := Loans.atomic h; contradiction
  | call f mem path => exact ⟨f,mem,rfl,rfl⟩

private theorem targets (im : Image p root sym unit cfg extraRule) (caller : f ∈ im.all)
    (hit : f.proc.code[pc]? = some (.step (.call name ts args ws) y n)) :
    ts = [] ∧ ((∃ child ∈ im.all, child.key.1 = name) ∨
      ∃ q, p.findProc? name = some q ∧ q.decl.nativeLeaf.isSome ∧ q.decl.callback.isNone) := by
  rcases im.callWith caller hit with regular | ⟨_,given⟩
  · obtain ⟨_,_,rule⟩ := regular
    cases rule with
    | iteration h => cases h
    | flagged _ h => have := flaggedAtom h; contradiction
    | cached _ _ h | primitive _ h => have := primitiveAtom h; contradiction
    | reload r => have := scalarAtom r.effect; contradiction
    | loan h => have := Loans.atomic h; contradiction
    | call f mem path => exact ⟨rfl,.inl ⟨f,mem,rfl⟩⟩
  · cases given with | call resolved native cb _ => exact ⟨rfl,.inr ⟨_,resolved,native,cb⟩⟩

private theorem localTarget (im : Image p root sym unit cfg extraRule) (caller : f ∈ im.all)
    (hit : f.proc.code[pc]? = some (.step (.call name ts args ws) y n))
    (found : p.findProc? name = some q) (local_ : q.decl.nativeLeaf.isSome = false) :
    ∃ child ∈ im.all, child.proc = q := by
  rcases (targets im caller hit).2 with ⟨child,mem,rfl⟩ | ⟨other,get,h,_⟩
  · exact ⟨child,mem,Option.some.inj (child.found.symm.trans found)⟩
  · cases Option.some.inj (get.symm.trans found)
    rw [local_] at h
    contradiction

theorem reached (im : Image p root sym unit cfg extraRule) (here : Vive.Core.Typing.Reached p root notes q pc) :
    ∃ f ∈ im.all, f.proc = q := by
  induction here with
  | enter found => exact ⟨_,im.first,Option.some.inj (im.found.symm.trans found)⟩
  | next _ _ _ prev => exact prev
  | call _ site found h prev =>
    obtain ⟨f,member,rfl⟩ := prev
    have none_ := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp h).1
    exact localTarget im member site found (by rw [none_]; rfl)
  | callback _ site found cb _ _ prev =>
    obtain ⟨f,member,rfl⟩ := prev
    rcases (targets im member site).2 with ⟨child,_,rfl⟩ | ⟨other,get,_,h⟩
    · cases Option.some.inj (child.found.symm.trans found)
      have h := child.callback
      rw [cb] at h
      contradiction
    · cases Option.some.inj (get.symm.trans found)
      rw [cb] at h
      contradiction

theorem concrete (im : Image p root sym unit cfg extraRule) : Typed.Instantiated p root notes := by
  intro q pc name ts xs ws y z reach site
  obtain ⟨f,member,rfl⟩ := reached im reach.reached
  exact (targets im member site).1

theorem dispatch (im : Image p root sym unit cfg extraRule) : Typed.Dispatch p root notes := by
  constructor
  intro q pc name ts xs ws y z target reach site found local_
  obtain ⟨f,member,rfl⟩ := reached im reach.reached
  obtain ⟨child,_,rfl⟩ := localTarget im member site found local_
  exact child.body

end ViveProofs.Renderer.Views.Group
