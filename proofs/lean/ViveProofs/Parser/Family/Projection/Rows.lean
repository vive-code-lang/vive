-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Projection
import ViveProofs.Parser.Family.Whole
import ViveProofs.Parser.Family.Assembly.Request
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

/-- The selected header includes all physical rows of a multiline loop.
    A condition or binding sees the same preceding codebooks as a loop. -/
inductive Choice (codes : Codes) (path : String) (lines : Array String) (row : ExpandedRow)
    (env : Substitution.Bindings) (previous : Option Bool) : Option (Nat × FamilyAssembly.Directive) → Prop where
  | plain (loop_ : ¬ (keyword? row == some "for"))
      (other : ¬ (keyword? row).any (["let", "if", "else"].contains ·)) :
      Choice codes path lines row env previous none
  | loop (key : keyword? row == some "for")
      (capture : Block.Capture path lines (row.origin.number-1) ts stop)
      (family : Selected codes path ⟨Block.source lines (row.origin.number-1) stop,{number:=row.origin.number-1+1}⟩ env f) :
      Choice codes path lines row env previous (some (stop, .rows f none))
  | staged (key : (keyword? row).any (["let", "if", "else"].contains ·))
      (use_ : Staged.Request path row.text row.origin.number env (Thunk.pure (.ok codes)) previous d) :
      Choice codes path lines row env previous (some (row.origin.number, d))

private theorem choice (h : action codes path lines r env prev = .ok d) (live : r.origin.number-1 < lines.size) :
    Choice codes path lines r env prev d := by
  unfold action FamilyDirective.staged at h
  dsimp only at h
  split at h
  next sel =>
    obtain ⟨⟨ts,stop⟩,header_,h⟩ := bind_ok h
    have capture := (Block.capture_iff live).mp header_
    obtain ⟨f,parsed,h⟩ := bind_ok h
    cases h
    exact .loop sel capture
      (selected (by simpa only [select,scanned_iff.mpr (capture.scan live),bind,Except.bind] using parsed))
  next other =>
    simp only [pure_bind] at h
    split at h
    next key =>
      obtain ⟨d,use_,h⟩ := bind_ok h
      cases h
      exact .staged key (Staged.read_iff.mp use_)
    next plain => cases h; exact .plain other plain

theorem choice_iff (live : row.origin.number-1 < lines.size) :
    action codes path lines row env previous = .ok d ↔ Choice codes path lines row env previous d := by
  refine ⟨fun h => choice h live,?_⟩
  intro selected
  cases selected with
  | plain outside none_ =>
    simp only [action,FamilyDirective.staged,if_neg outside,if_neg none_,pure_bind]; rfl
  | loop key capture header_ =>
    have ok := selected_iff.mpr header_
    simp only [select,scanned_iff.mpr (capture.scan live),bind,Except.bind] at ok
    simp only [action,key,↓reduceIte,(Block.capture_iff live).mpr capture,bind,Except.bind,ok]
    rfl
  | staged key use_ =>
    have outside : ¬ (keyword? row == some "for") := by
      intro h
      rw [beq_iff_eq.mp h] at key
      contradiction
    simp only [action,FamilyDirective.staged,if_neg outside,if_pos key,Staged.read_iff.mpr use_,
      bind,Except.bind,pure,Except.pure]

attribute [local irreducible] Substitution.instantiate

def boundRow (margin : Nat) (env : Substitution.Bindings) (r : ExpandedRow) :=
  Substitution.instantiate r.origin r.text margin env "  "

mutual
  /-- Nesting extends the bindings only within the indented body. -/
  inductive Rows (grouped : Bool) (codes : Codes) (path : String) (lines : Array String) :
      Substitution.Bindings → Option Bool → Nat → List ExpandedRow → List ExpandedRow → Prop where
    | nil : Rows grouped codes path lines env prev margin [] []
    | row (align : indent r = margin) (plain : Choice codes path lines r env prev none)
        (single : ¬FamilyFragment.invokes (boundRow margin env r))
        (rest : Rows grouped codes path lines env none margin tail out) :
        Rows grouped codes path lines env prev margin (r::tail)
          ((members grouped (boundRow margin env r)).toList ++ out)
    | supplied (align : indent r = margin) (plain : Choice codes path lines r env prev none)
        (call : FamilyFragment.invokes (boundRow margin env r) = true)
        (cut : CoreSyntax.Cut (fun r => margin < indent r) tail body next_)
        (rest : Rows grouped codes path lines env none margin next_ out) :
        Rows grouped codes path lines env prev margin (r::tail)
          ((r::body).map (boundRow margin env) ++ out)
    | binding (align : indent r = margin) (read : Choice codes path lines r env prev (some (stop, .binding key_ value_)))
        (rest : Rows grouped codes path lines (env.insert key_ value_) none margin tail out) :
        Rows grouped codes path lines env prev margin (r::tail) out
    | loop (align : indent r = margin) (read : Choice codes path lines r env prev (some (stop, .rows f test)))
        (cut : CoreSyntax.Cut (fun r => margin < indent r)
          (tail.dropWhile (·.origin.number ≤ stop)) (first::body) next_)
        (each : Copies grouped codes path lines env f.names (indent first) (first::body) f.rows.toList expanded)
        (rest : Rows grouped codes path lines env test margin next_ out) :
        Rows grouped codes path lines env prev margin (r::tail) (expanded ++ out)

  inductive Copies (grouped : Bool) (codes : Codes) (path : String) (lines : Array String) :
      Substitution.Bindings → Array String → Nat → List ExpandedRow →
        List (Array String) → List ExpandedRow → Prop where
    | nil : Copies grouped codes path lines env names m body [] []
    | cons (bound : Rows grouped codes path lines (env.insertMany (Vive.Surface.Frame.Substitution.columns names values)) none m body rows)
        (rest : Copies grouped codes path lines env names m body tail out) :
        Copies grouped codes path lines env names m body (values::tail) (rows ++ out)
end

private theorem copies (go : ∀ env acc out, emit grouped codes path lines env m body acc = .ok out →
    ∃ ys, Rows grouped codes path lines env none m body ys ∧ out.toList = acc.toList ++ ys)
    (h : List.foldlM (fun acc values =>
      emit grouped codes path lines (env.insertMany (Vive.Surface.Frame.Substitution.columns names values)) m body acc) acc vs = .ok out) :
    ∃ ys, Copies grouped codes path lines env names m body vs ys ∧ out.toList = acc.toList ++ ys := by
  induction vs generalizing acc with
  | nil => cases h; exact ⟨[],.nil,by simp⟩
  | cons v vs ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨mid,one,more⟩ := bind_ok h
    obtain ⟨xs,bound,a⟩ := go _ _ _ one
    obtain ⟨ys,rest,b⟩ := ih more
    exact ⟨xs ++ ys,.cons bound rest,by rw [b,a,List.append_assoc]⟩

theorem emitted (h : emit grouped codes path lines env m rows acc prev = .ok out)
    (live : ∀ r ∈ rows, r.origin.number-1 < lines.size) :
    ∃ ys, Rows grouped codes path lines env prev m rows ys ∧ out.toList = acc.toList ++ ys := by
  cases rows with
  | nil =>
    rw [CodeProjection.emit] at h
    · cases h; exact ⟨[],.nil,by simp⟩
    · simp
  | cons r tail =>
    rw [CodeProjection.emit] at h
    dsimp only at h
    split at h
    next aligned =>
      simp only [pure_bind] at h
      obtain ⟨d,chosen,h⟩ := bind_ok h
      have step := choice chosen (live r (.head _))
      have tail_ : ∀ y ∈ tail, y.origin.number-1 < lines.size := fun y mem => live y (.tail r mem)
      cases d with
      | none =>
        dsimp only at h
        split at h
        next call =>
          generalize eq : tail.span (fun r => m < indent r) = pair at h
          obtain ⟨body,next⟩ := pair
          have cut := CoreSyntax.cut_iff.mp eq
          obtain ⟨ys,rest,b⟩ := emitted h (fun y mem => tail_ y (cut.source.symm ▸ List.mem_append_right _ mem))
          exact ⟨_,.supplied (beq_iff_eq.mp aligned) step call cut rest,by simpa [List.append_assoc,boundRow] using b⟩
        next single =>
          obtain ⟨ys,rest,b⟩ := emitted h tail_
          exact ⟨_,.row (beq_iff_eq.mp aligned) step single rest,by simpa [List.append_assoc,boundRow] using b⟩
      | some pair =>
        obtain ⟨stop,op⟩ := pair
        cases op with
        | binding name value =>
          obtain ⟨ys,rest,b⟩ := emitted h tail_
          exact ⟨ys,.binding (beq_iff_eq.mp aligned) step rest,b⟩
        | rows f test =>
          dsimp only at h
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
            exact ⟨xs ++ ys,.loop (beq_iff_eq.mp aligned) step cut each rest,
              by rw [b,a,List.append_assoc]⟩
    next => contradiction
termination_by rows.length
decreasing_by
  all_goals
    subst_vars
    try have split_ := congrArg List.length cut.source; simp only [List.length_append] at split_
    try
      have shorter := (List.dropWhile_sublist (l:=tail) (fun r => r.origin.number ≤ stop)).length_le
      rw [cut.source, List.length_append, List.length_cons] at shorter
    simp only [List.length_cons, List.length_append]
    omega

end ViveProofs.Parser.Family.Projection
