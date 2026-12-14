-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Object

/-! Layout offsets and the source, element and permission of each
    accepted object loan. -/
namespace Vive.Core
namespace ObjectShape

private theorem offsets (fields : List α) (getLayout : α → Layout) (initial : Layout) :
    (fields.foldl (fun l x => l.place (getLayout x)) initial).offsets.length = initial.offsets.length + fields.length := by
  induction fields generalizing initial with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.foldl_cons, ih]
    simp only [Layout.place, List.length_cons]
    omega

theorem product_offsets (minimum : Nat) (fields : List ObjectShape) :
    (ObjectShape.product minimum fields).layout.offsets.length = fields.length := by
  rw [layout]
  simp [Layout.product, Layout.finish, offsets]

end ObjectShape

theorem Ty.wholeView_iff (actual formal : Ty) : actual.wholeView formal ↔
    (actual.referent matches .named .. | .array ..) ∧
    (formal = Ty.view true actual.referent ∨ formal = Ty.view false actual.referent) := by
  cases formal <;> simp [Ty.wholeView]
  case view edit t =>
    cases edit <;> by_cases he : t = actual.referent <;> simp [he] <;> cases actual.referent <;> rfl

theorem Ty.viewsElement_iff (formal elem : Ty) : formal.viewsElement elem ↔
    formal = .view true elem ∨ formal = .view false elem ∨ elem = .octet ∧ formal.isByteView := by
  cases formal <;> simp [Ty.viewsElement,Ty.isByteView]
  case view edit t => cases edit <;> simp

private theorem window (ok : Ty.viewsElement formal elem) : formal.isWindow := by
  rcases (Ty.viewsElement_iff ..).mp ok with rfl | rfl | ⟨_,view⟩
  · rfl
  · rfl
  · simp [Ty.isWindow,view]

private theorem loanFacts (ok : Ty.elementLoan? actual formal records = some (count,elem)) :
    formal.isWindow ∧ (count.element elem).plain ∧
    match (generalizing := false) count with
    | .fixed n shape => actual.referent = .array n elem ∧
        ObjectShape.ofType records elem = .ok (shape.getD (.scalar elem)) ∧
        (formal.isExclusiveView → !actual.isLoan)
    | .slice => actual = .slice elem ∧ formal = .view false elem
    | .buffer shape => actual = .buf elem ∧ ObjectShape.ofType records elem = .ok shape
    | .place shape => actual.referent = elem ∧ ObjectShape.ofType records elem = .ok shape ∧
        actual.wholeView formal ∧ (formal.isExclusiveView → !actual.isLoan) := by
  unfold Ty.elementLoan? at ok
  by_cases chosen : actual.wholeView formal
  · simp [chosen,guard,Option.bind_eq_some] at ok
    obtain ⟨perm,shape,repr,plain,rfl,eq⟩ := ok
    subst elem
    refine ⟨?_,plain,rfl,?_,chosen,?_⟩
    · cases formal <;> first | rfl | contradiction
    · cases e : ObjectShape.ofType records actual.referent <;> simp_all [Except.toOption]
    · intro edit; simpa [edit] using perm
  simp only [if_neg chosen] at ok
  split at ok <;> simp [guard,Option.bind_eq_some] at ok
  · rename_i n t source
    obtain ⟨perm,mode,shape,repr,plain,rfl,rfl⟩ := ok
    have full : ObjectShape.ofType records t = .ok shape := by
      cases e : ObjectShape.ofType records t <;> simp_all [Except.toOption]
    have same : (if t.isScalar then none else some shape).getD (.scalar t) = shape := by
      split
      · rename_i h
        rw [ObjectShape.ofType.eq_def,if_pos h] at full
        exact Except.ok.inj full
      · rfl
    simp only [LoanExtent.element,same]
    exact ⟨window mode,plain,source,full,fun edit => by simpa [edit] using perm⟩
  · obtain ⟨⟨rfl,plain⟩,rfl,rfl⟩ := ok
    exact ⟨rfl,by simpa [LoanExtent.element,ObjectShape.plain] using plain,rfl,rfl⟩
  · obtain ⟨mode,shape,repr,plain,rfl,eq⟩ := ok
    rw [eq] at mode repr ⊢
    exact ⟨window mode,plain,rfl,by cases e : ObjectShape.ofType records elem <;> simp_all [Except.toOption]⟩

theorem Ty.elementLoan_spec (ok : Ty.elementLoan? actual formal records = some (count,elem)) :
    actual.referent = count.sourceType elem ∧ formal.isWindow ∧ (count.element elem).plain := by
  obtain ⟨window,plain,source⟩ := loanFacts ok
  refine ⟨?_,window,plain⟩
  cases count <;> rw [source.1] <;> rfl

theorem Ty.elementLoan_fixed (ok : Ty.elementLoan? actual formal records = some (.fixed n shape,t)) :
    actual.referent = .array n t ∧ ObjectShape.ofType records t = .ok (shape.getD (.scalar t)) :=
  ⟨(loanFacts ok).2.2.1,(loanFacts ok).2.2.2.1⟩

theorem Ty.elementLoan_slice (ok : Ty.elementLoan? actual formal records = some (.slice,t)) :
    actual = Ty.slice t := (loanFacts ok).2.2.1

theorem Ty.elementLoan_buffer (ok : Ty.elementLoan? actual formal records = some (.buffer shape,t)) :
    actual = Ty.buf t ∧ ObjectShape.ofType records t = .ok shape := (loanFacts ok).2.2

theorem Ty.elementLoan_place (ok : Ty.elementLoan? actual formal records = some (.place shape,t)) :
    actual.referent = t ∧ ObjectShape.ofType records t = .ok shape ∧
    actual.wholeView formal ∧ (formal.isExclusiveView → !actual.isLoan) := (loanFacts ok).2.2

theorem Ty.elementLoan_owned (ok : Ty.elementLoan? actual formal records = some (count,elem))
    (edit : formal.isExclusiveView) : !actual.isLoan := by
  have source := (loanFacts ok).2.2
  cases count with
  | slice => rw [source.2] at edit; contradiction
  | buffer _ => rw [source.1]; rfl
  | place _ => exact source.2.2.2 edit
  | fixed _ _ => exact source.2.2 edit

theorem Ty.elementLoan_exclusive (ok : Ty.elementLoan? actual formal records = some (count,elem))
    (edit : formal.isExclusiveView) : actual = count.sourceType elem ∧ count ≠ .slice := by
  have owned := Ty.elementLoan_owned ok edit
  have src := (Ty.elementLoan_spec ok).1
  constructor
  · cases actual <;> first | exact src | contradiction
  · intro eq
    subst count
    rw [Ty.elementLoan_slice ok] at owned
    contradiction

end Vive.Core
