-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.PlanFile

namespace Vive.Compiler.Package.PlanFile
open Lean Core

private theorem sameText_sound {render : α → String} {a b : α} (h : sameText render a b) : render a = render b := by
  simpa only [sameText, withPtrEq, beq_iff_eq] using h

theorem Term.sound {a b : Term} : a.same b → a.text = b.text := by
  cases a <;> cases b <;> simp only [Term.same, Bool.false_eq_true, false_implies, Bool.and_eq_true]
  · exact sameText_sound
  · rename_i x y
    rintro ⟨⟨hs,hd⟩,hc⟩
    obtain ⟨he,hf,hu,hm⟩ := of_decide_eq_true hs
    have d := sameText_sound hd
    have c := sameText_sound hc
    cases x; cases y
    dsimp at he hf hu hm
    cases he; cases hf; cases hu; cases hm
    exact d.trans c

private theorem interned (h : State.intern s x = (u,i)) :
    ∃ ys, u.terms = s.terms ++ ys ∧ (u.terms.map Term.text)[i]? = some x.text := by
  unfold State.intern at h
  split at h
  · rename_i j hit
    cases h
    unfold State.find? at hit
    obtain ⟨n,_,hit⟩ := Option.bind_eq_some.mp hit
    obtain ⟨old,atN,hit⟩ := Option.bind_eq_some.mp hit
    by_cases ok : x.same old
    · simp [guard,ok] at hit
      subst n
      exact ⟨#[],by simp,by simp [Array.getElem?_map,atN,Term.sound ok]⟩
    · simp [guard,ok] at hit; cases hit
  · cases h
    exact ⟨#[x],Array.push_eq_append,by rw [Array.getElem?_map,Array.getElem?_push_eq]; rfl⟩

private theorem collected (h : State.collect s acc xs = (u,ids)) :
    ∃ ys, u.terms = s.terms ++ ys ∧ ∀ more : Array Term,
      let get := fun i : Nat => ((u.terms ++ more).map Term.text)[i]?
      ids.toList.map get = acc.toList.map get ++ xs.map (some ∘ Term.text) := by
  induction xs generalizing s acc with
  | nil => cases h; exact ⟨#[],by simp,by simp⟩
  | cons x xs ih =>
    cases step : s.intern x with | mk next i =>
    obtain ⟨a,first,atI⟩ := interned step
    simp only [State.collect,step] at h
    obtain ⟨b,last,look⟩ := ih h
    refine ⟨a ++ b,by rw [last,first,Array.append_assoc],fun more => ?_⟩
    have get : ((u.terms ++ more).map Term.text)[i]? = some x.text := by
      rw [last,Array.append_assoc,Array.map_append,
          Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp atI).choose,atI]
    simpa [-Array.map_append,-Array.getElem?_map,get,List.append_assoc] using look more

/-- Each new row extends the same dictionary and preserves its complete ordered recipe. -/
theorem encoded (h : encode t r = (u,row)) :
    row.header = header r ∧
    t.terms.map Term.text ++ row.parts = u.terms.map Term.text ∧
    row.records.toList.map (fun i => (u.terms.map Term.text)[i]?) =
      r.records.map (fun a => some (Term.record a).text) ∧
    row.bodies.toList.map (fun i => (u.terms.map Term.text)[i]?) =
      r.bodies.map (fun b => some (Term.worker b).text) := by
  cases h₁ : t.collect #[] (r.records.map Term.record) with | mk mid rs =>
  cases h₂ : mid.collect #[] (r.bodies.map Term.worker) with | mk stop bs =>
  simp only [encode,h₁,h₂] at h
  cases h
  obtain ⟨a,first,records⟩ := collected h₁
  obtain ⟨b,last,bodies⟩ := collected h₂
  refine ⟨rfl,?_,?_,?_⟩
  · simp only [last,first,Array.append_assoc,Array.size_append]
    rw [← Array.size_append,Array.extract_append_right,Array.extract_size]
    exact Array.map_append.symm
  · simpa [←last,Function.comp_def] using records b
  · simpa [Function.comp_def] using bodies #[]

end Vive.Compiler.Package.PlanFile
