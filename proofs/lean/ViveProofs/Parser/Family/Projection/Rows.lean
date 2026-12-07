-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Projection
import ViveProofs.Parser.Family.Whole
import ViveProofs.Parser.Family.Block.Capture
import ViveProofs.CoreSyntax.Delimiter

namespace ViveProofs.Parser.Family.Projection
open Vive.Surface Vive.Surface.Frame Vive.Surface.Frame.CodeProjection
open Vive.Core.Result (bind_ok)

/-- The header reads a complete selector after substituting its outer bindings. -/
def Selected (codes : Codes) (path : String) (row : ExpandedRow)
    (env : Substitution.Bindings) (f : Family) :=
  ∃ ts t, lexFrame path row.text row.origin.number = .ok ts ∧
    Header (some {codes, collection := fun k => env.getD k k}) {path,tokens := (rowTemplate ts).map (fun x =>
      if x.text.contains '{' then {x with text := Substitution.text x.text env} else x)} f t ∧
    (token t).text = "<eof>"

private theorem selected (h : select codes path row env = .ok f) : Selected codes path row env f := by
  unfold select selectTokens at h
  obtain ⟨ts,scan,h⟩ := bind_ok h
  obtain ⟨⟨g,u⟩,done,h⟩ := bind_ok h
  cases h
  obtain ⟨t,read,eof,_⟩ := end_check.mp done
  exact ⟨ts,t,scan,header_iff.mp read,eof⟩

theorem selected_iff : select codes path row env = .ok f ↔ Selected codes path row env f := by
  refine ⟨selected,?_⟩
  rintro ⟨ts,t,scan,header_,eof⟩
  have done := end_check.mpr ⟨t,header_iff.mpr header_,eof,rfl⟩
  simp only [select,selectTokens,Vive.Surface.Frame.Family.Scope.inRows,scan,bind,Except.bind,done]
  rfl

mutual
  /-- Nesting extends the bindings only within the indented body. -/
  inductive Rows (codes : Codes) (path : String) (lines : Array String) :
      Substitution.Bindings → Nat → List ExpandedRow → List ExpandedRow → Prop where
    | nil : Rows codes path lines env margin [] []
    | row (align : indent r = margin) (plain : ¬FamilyDirective.selection r.text.toSubstring.trimLeft)
        (rest : Rows codes path lines env margin tail out) :
        Rows codes path lines env margin (r::tail)
          ((members (Substitution.instantiate r.origin r.text margin env "  ")).toList ++ out)
    | loop (align : indent r = margin) (loop_ : FamilyDirective.selection r.text.toSubstring.trimLeft)
        (capture : Block.Capture path lines (r.origin.number-1) ts stop)
        (family : Selected codes path ⟨Block.source lines (r.origin.number-1) stop,{number:=r.origin.number-1+1}⟩ env f)
        (cut : CoreSyntax.Cut (fun r => margin < indent r)
          (tail.dropWhile (·.origin.number ≤ stop)) (first::body) next_)
        (each : Copies codes path lines env f.names (indent first) (first::body) f.rows.toList expanded)
        (rest : Rows codes path lines env margin next_ out) :
        Rows codes path lines env margin (r::tail) (expanded ++ out)

  inductive Copies (codes : Codes) (path : String) (lines : Array String) :
      Substitution.Bindings → Array String → Nat → List ExpandedRow →
        List (Array String) → List ExpandedRow → Prop where
    | nil : Copies codes path lines env names m body [] []
    | cons (bound : Rows codes path lines (env.insertMany (Vive.Surface.Frame.Substitution.columns names values)) m body rows)
        (rest : Copies codes path lines env names m body tail out) :
        Copies codes path lines env names m body (values::tail) (rows ++ out)
end

private theorem copies (go : ∀ env acc out, emit codes path lines env m body acc = .ok out →
    ∃ ys, Rows codes path lines env m body ys ∧ out.toList = acc.toList ++ ys)
    (h : List.foldlM (fun acc values =>
      emit codes path lines (env.insertMany (Vive.Surface.Frame.Substitution.columns names values)) m body acc) acc vs = .ok out) :
    ∃ ys, Copies codes path lines env names m body vs ys ∧ out.toList = acc.toList ++ ys := by
  induction vs generalizing acc with
  | nil => cases h; exact ⟨[],.nil,by simp⟩
  | cons v vs ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨mid,one,more⟩ := bind_ok h
    obtain ⟨xs,bound,a⟩ := go _ _ _ one
    obtain ⟨ys,rest,b⟩ := ih more
    exact ⟨xs ++ ys,.cons bound rest,by rw [b,a,List.append_assoc]⟩

theorem emitted (h : emit codes path lines env m rows acc = .ok out)
    (live : ∀ r ∈ rows, r.origin.number-1 < lines.size) :
    ∃ ys, Rows codes path lines env m rows ys ∧ out.toList = acc.toList ++ ys := by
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
        obtain ⟨⟨ts,stop⟩,header_,h⟩ := bind_ok h
        have at_ := live r (.head _)
        have capture := (Block.capture_iff at_).mp header_
        obtain ⟨f,parsed,h⟩ := bind_ok h
        have full : Selected codes path ⟨Block.source lines (r.origin.number-1) stop,{number:=r.origin.number-1+1}⟩ env f :=
          selected (by simpa only [select,scanned_iff.mpr (capture.scan at_),bind,Except.bind] using parsed)
        generalize eq : (tail.dropWhile (·.origin.number ≤ stop)).span (fun r => m < indent r) = pair at h
        obtain ⟨body,next⟩ := pair
        cases body with
        | nil => contradiction
        | cons first body =>
          have cut := CoreSyntax.cut_iff.mp eq
          have inside : ∀ y ∈ first :: body ++ next, y.origin.number-1 < lines.size := by
            intro y mem
            exact live y (.tail r (List.dropWhile_subset _ (cut.source.symm ▸ mem)))
          obtain ⟨mid,all,more⟩ := bind_ok h
          rw [← Array.foldlM_toList] at all
          obtain ⟨xs,each,a⟩ := copies (fun _ _ _ h =>
            emitted h (fun y mem => inside y (List.mem_append_left _ mem))) all
          obtain ⟨ys,rest,b⟩ := emitted more (fun y mem => inside y (List.mem_append_right _ mem))
          exact ⟨xs ++ ys,.loop (beq_iff_eq.mp aligned) sel capture full cut each rest,
            by rw [b,a,List.append_assoc]⟩
      next plain =>
        obtain ⟨ys,rest,b⟩ := emitted h (fun y mem => live y (.tail _ mem))
        exact ⟨_,.row (beq_iff_eq.mp aligned) plain rest,by simpa [List.append_assoc] using b⟩
    next => contradiction
termination_by rows.length
decreasing_by
  all_goals
    subst_vars
    try
      have shorter := (List.dropWhile_sublist (l:=tail) (fun r => r.origin.number ≤ stop)).length_le
      rw [cut.source, List.length_append, List.length_cons] at shorter
    simp only [List.length_cons, List.length_append]
    omega

end ViveProofs.Parser.Family.Projection
