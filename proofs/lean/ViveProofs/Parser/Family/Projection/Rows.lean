-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Projection
import ViveProofs.Parser.Family.Whole
import ViveProofs.CoreSyntax.Delimiter

namespace ViveProofs.Parser.Family.Projection
open Vive.Surface Vive.Surface.Frame Vive.Surface.Frame.CodeProjection
open Vive.Core.Result (bind_ok)

/-- The header reads a complete selector after substituting its outer bindings. -/
def Selected (codes : Codes) (path : String) (row : ExpandedRow)
    (env : Substitution.Bindings) (f : Family) :=
  ∃ ts t, lexFrame path row.text row.origin.number = .ok ts ∧
    Header (some { codes }) {path,tokens := (rowTemplate ts).map (fun x =>
      if x.text.contains '{' then {x with text := Substitution.text x.text env} else x)} f t ∧
    (token t).text = "<eof>"

private theorem selected (h : select codes path row env = .ok f) : Selected codes path row env f := by
  unfold select at h
  obtain ⟨ts,scan,h⟩ := bind_ok h
  obtain ⟨⟨g,u⟩,done,h⟩ := bind_ok h
  cases h
  obtain ⟨t,read,eof,_⟩ := end_check.mp done
  exact ⟨ts,t,scan,header_iff.mp read,eof⟩

theorem selected_iff : select codes path row env = .ok f ↔ Selected codes path row env f := by
  refine ⟨selected,?_⟩
  rintro ⟨ts,t,scan,header_,eof⟩
  have done := end_check.mpr ⟨t,header_iff.mpr header_,eof,rfl⟩
  simp only [select,scan,bind,Except.bind,done]
  rfl

mutual
  /-- Nesting extends the bindings only within the indented body. -/
  inductive Rows (codes : Codes) (path : String) :
      Substitution.Bindings → Nat → List ExpandedRow → List ExpandedRow → Prop where
    | nil : Rows codes path env margin [] []
    | row (align : indent r = margin) (plain : ¬FamilyDirective.selection r.text.toSubstring.trimLeft)
        (rest : Rows codes path env margin tail out) :
        Rows codes path env margin (r::tail)
          (Substitution.instantiate r.origin r.text margin env "  " :: out)
    | loop (align : indent r = margin) (loop_ : FamilyDirective.selection r.text.toSubstring.trimLeft)
        (family : Selected codes path r env f)
        (cut : CoreSyntax.Cut (fun r => margin < indent r) tail (first::body) next_)
        (each : Copies codes path env f.names (indent first) (first::body) f.rows.toList expanded)
        (rest : Rows codes path env margin next_ out) :
        Rows codes path env margin (r::tail) (expanded ++ out)

  inductive Copies (codes : Codes) (path : String) :
      Substitution.Bindings → Array String → Nat → List ExpandedRow →
        List (Array String) → List ExpandedRow → Prop where
    | nil : Copies codes path env names m body [] []
    | cons (bound : Rows codes path (env.insertMany (Vive.Surface.Frame.Substitution.columns names values)) m body rows)
        (rest : Copies codes path env names m body tail out) :
        Copies codes path env names m body (values::tail) (rows ++ out)
end

private theorem copies (go : ∀ env acc out, emit codes path env m body acc = .ok out →
    ∃ ys, Rows codes path env m body ys ∧ out.toList = acc.toList ++ ys)
    (h : List.foldlM (fun acc values =>
      emit codes path (env.insertMany (Vive.Surface.Frame.Substitution.columns names values)) m body acc) acc vs = .ok out) :
    ∃ ys, Copies codes path env names m body vs ys ∧ out.toList = acc.toList ++ ys := by
  induction vs generalizing acc with
  | nil => cases h; exact ⟨[],.nil,by simp⟩
  | cons v vs ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨mid,one,more⟩ := bind_ok h
    obtain ⟨xs,bound,a⟩ := go _ _ _ one
    obtain ⟨ys,rest,b⟩ := ih more
    exact ⟨xs ++ ys,.cons bound rest,by rw [b,a,List.append_assoc]⟩

theorem emitted (h : emit codes path env m rows acc = .ok out) :
    ∃ ys, Rows codes path env m rows ys ∧ out.toList = acc.toList ++ ys := by
  cases rows with
  | nil =>
    rw [emit] at h
    · cases h; exact ⟨[],.nil,by simp⟩
    · simp
  | cons r tail =>
    rw [emit] at h
    dsimp only at h
    split at h
    next aligned =>
      simp only [pure_bind] at h
      split at h
      next sel =>
        obtain ⟨f,parsed,h⟩ := bind_ok h
        generalize eq : tail.span (fun r => m < indent r) = pair at h
        obtain ⟨body,next⟩ := pair
        cases body with
        | nil => contradiction
        | cons first body =>
          have cut := CoreSyntax.cut_iff.mp eq
          obtain ⟨mid,all,more⟩ := bind_ok h
          rw [← Array.foldlM_toList] at all
          obtain ⟨xs,each,a⟩ := copies (fun _ _ _ h => emitted h) all
          obtain ⟨ys,rest,b⟩ := emitted more
          exact ⟨xs ++ ys,.loop (beq_iff_eq.mp aligned) sel (selected parsed) cut each rest,
            by rw [b,a,List.append_assoc]⟩
      next plain =>
        obtain ⟨ys,rest,b⟩ := emitted h
        exact ⟨_,.row (beq_iff_eq.mp aligned) plain rest,by simpa using b⟩
    next => contradiction
termination_by rows.length
decreasing_by
  all_goals
    subst_vars
    try rw [cut.source]
    simp only [List.length_cons, List.length_append]
    omega

end ViveProofs.Parser.Family.Projection
