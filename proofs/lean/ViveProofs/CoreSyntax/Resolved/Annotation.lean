-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Operands
import Vive.Frontend.Header
import ViveProofs.CoreSyntax.Header.Fields

/-! A type annotation specifies either one name, alternatives in the
    authored order, or an ordered pair of origins (VC-005). -/

namespace ViveProofs.CoreSyntax.Resolved
open Vive.Core
open ViveProofs.Text
open Vive.Frontend.Header (annotation lender)
open CoreSyntax.Header (Name bind_iff identifier_iff)

/-- Origins can name a local, a protected or marked slot, or an authored
    path of ordinary names in a Core instruction body. -/
def Lender (n : String) :=
  let parts := n.splitOn "."
  Name n ∨ (Grammar.Lexical.QuotedOperand n ∨ Vive.Identifier.privateName n ∨ Vive.Frontend.Layouts.hiddenOperand n) ∨
    (n.contains '.' ∧ (Name (parts.headD "") ∨ Grammar.Lexical.QuotedOperand (parts.headD "")) ∧
      ∀ part ∈ parts.tail, Name part)

theorem lender_iff : lender text = .ok name ↔ Lender text ∧ name = text := by
  unfold lender
  split <;> rename_i h <;>
    simp only [Vive.Frontend.Header.groupPath,Grammar.Lexical.operandRoot_iff,Bool.or_eq_true,
      Bool.and_eq_true,List.all_eq_true,Grammar.Lexical.name_iff,or_assoc] at h
  · have allowed : Lender text := by simpa only [Lender,Name,or_assoc] using h
    simp only [allowed,true_and,Except.ok.injEq,eq_comm]
  · have no : ¬ Lender text := by simpa only [Lender,Name,or_assoc] using h
    rw [identifier_iff]
    have bad : ¬ Name text := fun ok => no (.inl ok)
    simp only [bad,no,false_and]

private theorem names_iff : (names : List String).mapM lender = .ok xs ↔
    names = xs ∧ ∀ n ∈ names, Lender n := by
  induction names generalizing xs with
  | nil => simp [pure, Except.pure]
  | cons head tail ih =>
    rw [List.mapM_cons]
    simp only [bind_iff, lender_iff, ih, pure, Except.pure, Except.ok.injEq, List.forall_mem_cons]
    constructor
    · rintro ⟨_,⟨h,rfl⟩,_,⟨rfl,t⟩,rfl⟩
      exact ⟨rfl,h,t⟩
    · rintro ⟨rfl,h,t⟩
      exact ⟨head, ⟨h,rfl⟩, tail, ⟨rfl,t⟩, rfl⟩

inductive Annotation (raw : String) : String → Option (LoanOrigin String) → Prop where
  | plain (source : Delimited '@' raw.toList [ty]) : Annotation raw ty none
  | choices {roots names : String} (source : Delimited '@' raw.toList [ty,roots]) (single : Delimited '&' roots.toList [names])
      (ordered : Delimited '|' names.toList (first :: rest)) (valid : ∀ n ∈ first :: rest, Lender n) :
      Annotation raw ty (some (LoanOrigin.choices first rest ()))
  | pair {roots : String} (source : Delimited '@' raw.toList [ty,roots]) (paired : Delimited '&' roots.toList [a,b])
      (first : Lender a) (second : Lender b) : Annotation raw ty (some (.product a b))

theorem annotation_iff : annotation name raw = .ok (ty,origins) ↔ Annotation raw ty origins := by
  constructor
  · intro parsed
    unfold annotation at parsed
    split at parsed
    · rename_i rawTy spelling
      cases parsed
      exact .plain ((splitOn_iff raw '@').mp spelling)
    · rename_i rawTy roots spelling
      split at parsed
      · rename_i names one
        obtain ⟨xs,read,done⟩ := Result.bind_ok parsed
        cases xs with
        | nil => contradiction
        | cons head tail =>
          cases done
          obtain ⟨full,valid⟩ := names_iff.mp read
          exact .choices ((splitOn_iff raw '@').mp spelling) ((splitOn_iff roots '&').mp one)
            ((splitOn_iff names '|').mp full) (full ▸ valid)
      · rename_i a b pair
        simp only [bind_iff, lender_iff, pure, Except.pure, Except.ok.injEq] at parsed
        obtain ⟨_,⟨va,rfl⟩,_,⟨vb,rfl⟩,eq⟩ := parsed
        cases eq
        exact .pair ((splitOn_iff raw '@').mp spelling) ((splitOn_iff roots '&').mp pair) va vb
      · contradiction
    · contradiction
  · intro parsed
    cases parsed with
    | plain spelling =>
      have src : raw.splitOn "@" = [_] := (splitOn_iff raw '@').mpr spelling
      simp [annotation, src, pure, Except.pure]
    | @choices _ _ roots names spelling single ordered valid =>
      have src : raw.splitOn "@" = [_,roots] := (splitOn_iff raw '@').mpr spelling
      have one : roots.splitOn "&" = [names] := (splitOn_iff roots '&').mpr single
      have order : names.splitOn "|" = _ := (splitOn_iff names '|').mpr ordered
      have read := names_iff.mpr ⟨rfl,valid⟩
      simp [annotation, src, one, order, read, bind, Except.bind, pure, Except.pure]
    | @pair _ _ roots spelling paired a b =>
      have src : raw.splitOn "@" = [_,roots] := (splitOn_iff raw '@').mpr spelling
      have pair : roots.splitOn "&" = _ := (splitOn_iff roots '&').mpr paired
      simp [annotation, src, pair, lender_iff.mpr ⟨a,rfl⟩, lender_iff.mpr ⟨b,rfl⟩,
        bind, Except.bind, pure, Except.pure]

theorem Annotation.names (h : Annotation raw ty (some origins)) :
    ∀ n ∈ origins.roots, Lender n := by
  generalize e : some origins = value at h
  cases h with
  | plain _ => contradiction
  | @choices head tail _ _ _ _ _ valid =>
    cases e
    cases tail <;> exact valid
  | pair _ _ a b =>
    cases e
    simp [LoanOrigin.roots, a, b]

end ViveProofs.CoreSyntax.Resolved
