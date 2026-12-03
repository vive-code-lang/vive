-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Names

/-! Membership queries retain the original literal collection. The
    lexical evaluator supplies the names of computed endpoints. -/
namespace Vive.Compiler.Correspondence.Framed.Collection
open Surface (Expr)

inductive Style (α : Type) where
  | words (jump : Bool)
  | bounds (lo hi : α)
  | constants

inductive Pattern (α : Type) where
  | words (keys : List Nat) (jump : Bool)
  | bounds (lo hi : α)
  | constants (lo hi : Nat)

def literal : Expr → Option Nat
  | .literal _ v => some v
  | _ => none

def written (e : Expr) (style : Style α) : Option (Pattern α) := do
  let .call op args := e | none
  let _ :: rest := args.toList | none
  match op.text,rest,style with
  | "in []",xs,.words jump => return .words (← xs.mapM literal) jump
  | "in ..",[_,_],.bounds lo hi => return .bounds lo hi
  | "in ..",[a,b],.constants => return .constants (← literal a) (← literal b)
  | _,_,_ => none

structure Site where
  token : Expr
  subject : String
  style : Style String
  first : String
  yes : String
  no : String

theorem literals_mem (xs : List Expr) (got : xs.mapM literal = some keys) :
    k ∈ keys ↔ ∃ item ∈ xs, literal item = some k := by
  induction xs generalizing keys with
  | nil => cases got; simp
  | cons x xs ih =>
    cases head : literal x <;> cases tail_ : xs.mapM literal <;> simp [List.mapM_cons,head,tail_] at got
    subst keys
    simp only [List.mem_cons,ih tail_]
    constructor
    · rintro (rfl | ⟨w,mem,h⟩)
      · exact ⟨x,.inl rfl,head⟩
      · exact ⟨w,.inr mem,h⟩
    · rintro ⟨w,rfl|mem,eq⟩
      · exact .inl (Option.some.inj (eq.symm.trans head))
      · exact .inr ⟨w,mem,eq⟩

theorem written_keys {e : Expr} {style : Style α} (got : written e style = some (.words keys tail_)) :
    ∃ op args subject xs, e = .call op args ∧ op.text = "in []" ∧ args.toList = subject :: xs ∧
      ∀ k, k ∈ keys ↔ ∃ item ∈ xs, literal item = some k := by
  unfold written at got
  split at got
  · rename_i op args
    split at got
    · rename_i subject xs row
      split at got
      · rename_i end_ tag
        obtain ⟨_,h,eq⟩ := Option.bind_eq_some.mp got
        cases eq
        exact ⟨_,_,_,_,rfl,tag,row,fun _ => literals_mem _ h⟩
      · cases got
      · simp [Option.bind_eq_some] at got
      · contradiction
    · contradiction
  · contradiction

end Vive.Compiler.Correspondence.Framed.Collection
