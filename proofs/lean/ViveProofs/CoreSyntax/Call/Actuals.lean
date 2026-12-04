-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Syntax.CallResults
import ViveProofs.CoreSyntax.Call.Forwarding
import ViveProofs.Text.Prefix

/-! The physical cut and its lowered place list select the same
    ordered bindings. Only a standalone marker changes the mode.
    Replacing an input by a compiler-generated scratch place
    preserves the operand position of every later input. -/
namespace ViveProofs.CoreSyntax.Call.Forwarding
open Vive.Source.Call (resultArguments parseInputs select parse)

private theorem select_map {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (src dst : α) (from_ to_ : β) (g : α → Bool) (h : β → Bool)
    (first : ∀ x, f x = from_ ↔ x = src) (only : ∀ x, f x = to_ ↔ x = dst)
    (filter_ : ∀ x, h (f x) = g x) (ws : List α) :
    (select from_ to_ h (ws.map f)).1 = (select src dst g ws).1.map (List.map f) ∧
      (select from_ to_ h (ws.map f)).2 = (select src dst g ws).2.map f := by
  have head_ : ((ws.map f).head? == some from_) = (ws.head? == some src) := by
    apply Bool.eq_iff_iff.mpr
    cases ws <;> simp [first]
  have whole (xs : List α) : (xs.map f == [to_]) = (xs == [dst]) := by
    apply Bool.eq_iff_iff.mpr
    cases xs <;> simp [only]
  have strip (m : Bool) : (if m then (ws.map f).drop 1 else ws.map f) = (if m then ws.drop 1 else ws).map f := by
    cases m <;> cases ws <;> rfl
  have kept (xs : List α) : (xs.map f).filter (!h ·) = (xs.filter (!g ·)).map f := by
    simp only [List.filter_map,Function.comp_def,filter_]
  have choice (m : Bool) (xs : List α) :
      (if (xs.map f).isEmpty && !m then none else some (if xs.map f == [to_] then [] else xs.map f)) =
        (if xs.isEmpty && !m then none else some (if xs == [dst] then [] else xs)).map (List.map f) := by
    have e : (xs.map f).isEmpty = xs.isEmpty := by cases xs <;> rfl
    rw [whole,e]
    split
    · rfl
    · split <;> rfl
  simp only [select,head_,strip,List.partition_eq_filter_filter,Function.comp_def,kept]
  exact ⟨choice _ _,by simp only [List.filter_map,Function.comp_def,filter_]⟩

theorem plain_inputs (no : "=>" ∉ words) : parseInputs words = .ok (parse words) := by
  simp [parseInputs,no,pure,Except.pure]

private theorem ordinary (words : List String) : bundle (words.map bare) = parse words := by
  obtain ⟨a,b⟩ := select_map bare "with" "-" (bare "with") (bare "-") (·.startsWith "@") grant
    (by simp [bare]) (by simp [bare]) (by simp [bare,grant]) words
  change chosen (words.map bare) = (parse words).operands.map (List.map bare) at a
  change offered (words.map bare) = (parse words).grants.map bare at b
  unfold bundle
  rw [a,b]
  cases parse words with
  | mk args caps => cases args <;> simp [List.map_map,Function.comp_def,bare]

theorem binding_iff : parseInputs words = .ok call_ ↔ Binding words call_ := by
  by_cases exists_ : "=>" ∈ words
  · have path : parseInputs words = (resultArguments words).map bundle := by
      unfold parseInputs
      simp only [List.contains_eq_mem,exists_,decide_true,if_true,pure_bind]
      cases resultArguments words <;> rfl
    rw [path]
    simp only [Binding,←groups_iff]
    cases resultArguments words <;> simp [eq_comm,Except.map]
  · simp only [plain_inputs exists_,Binding,←groups_iff,groups_iff.mpr (plain exists_),Except.ok.injEq]
    simp [ordinary,eq_comm]

def actual (callee : String) (pc : Nat) : Input → String
  | (src, none) => src
  | (src, some dst) => Vive.Core.Syntax.resultWord callee pc src dst

private theorem leading : (actual callee pc (src,some dst)).toList.head? = some 'r' := by
  rfl

private theorem key {marker : String} (head_ : marker.toList.head? ≠ some 'r') (w : Input) :
    actual callee pc w = marker ↔ w = bare marker := by
  obtain ⟨src,dst⟩ := w
  cases dst with
  | none => simp [actual,bare]
  | some dst =>
    have no : actual callee pc (src,some dst) ≠ marker := fun e => head_ (e ▸ leading)
    simp [no,bare]

private theorem flag (w : Input) : (actual callee pc w).startsWith "@" = grant w := by
  obtain ⟨src,dst⟩ := w
  cases dst with
  | none => simp [actual,grant]
  | some dst =>
    apply Bool.eq_false_iff.mpr
    rintro has
    obtain ⟨tail,eq⟩ := (Text.startsWith_iff _ _).mp has
    have head_ := leading (callee := callee) (pc := pc) (src := src) (dst := dst)
    rw [eq] at head_
    cases head_

theorem positions (xs : List Input) :
    (parse (xs.map (actual callee pc))).operands = (chosen xs).map (List.map (actual callee pc)) :=
  (select_map (actual callee pc) (bare "with") (bare "-") "with" "-" grant (·.startsWith "@")
    (key (by decide)) (key (by decide)) flag xs).1

end ViveProofs.CoreSyntax.Call.Forwarding
