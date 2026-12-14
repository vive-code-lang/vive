-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Names
import Vive.Core.ByteLiterals.Decode
import Vive.Surface.Frame.Family.StaticWord

/-! Membership queries retain the original constant expressions. The
    lexical evaluator supplies the names of computed endpoints. -/
namespace Vive.Compiler.Correspondence.Framed.Collection
open Surface (Expr)
open Surface.Frame.StaticWord (Scope)

structure Bitmap (β : Type) where
  count : Nat
  payload? : Option β
  bit : β
  jump : Bool

inductive Style (α β : Type) where
  | bytes (layout : Option (Bitmap β))
  | words (jump : Bool)
  | bounds (lo hi : α)
  | constants

inductive Pattern (α β : Type) where
  | bytes (keys : List Nat) (layout : Option (Bitmap β))
  | words (keys : List Nat) (jump : Bool)
  | bounds (lo hi : α) (inclusive : Bool)
  | constants (lo hi : Nat) (inclusive : Bool)

def literal : Expr → Option Nat
  | .literal _ v => some v
  | .unary {text := "-", ..} (.literal _ 0) => some 0
  | e => Surface.Frame.wordConstant? e

def constantMember? (scope : Scope) (e : Expr) : Option Nat := do
  let .ofNat n ← (Surface.Frame.StaticWord.setMember scope "" e).toOption | none
  return n

def written (scope : Scope) (e : Expr) (style : Style α β) : Option (Pattern α β) := do
  let .call op args := e | none
  let _ :: rest := args.toList | none
  match op.text,rest,style with
  | "in []",xs,.words jump => return .words (← xs.mapM (constantMember? scope)) jump
  | kind,[_,_],.bounds lo hi => return .bounds lo hi (← Surface.inclusiveRange? kind)
  | kind,[a,b],.constants => return .constants (← literal a) (← literal b) (← Surface.inclusiveRange? kind)
  | "in bytes",[.name t],.bytes layout =>
    let keys ← (Core.ByteLiterals.decode t.text).toOption
    return .bytes (keys.toList.map UInt8.toNat) layout
  | _,_,_ => none

structure Site where
  token : Expr
  subject : String
  style : Style String String
  first : String
  yes : String
  no : String
  scope : Scope

private theorem keys_mem (xs : List Expr) (got : xs.mapM (constantMember? scope) = some keys) :
    k ∈ keys ↔ ∃ item ∈ xs, constantMember? scope item = some k := by
  induction xs generalizing keys with
  | nil => cases got; simp
  | cons x xs ih =>
    cases head : constantMember? scope x <;> cases tail_ : xs.mapM (constantMember? scope) <;> simp [List.mapM_cons,head,tail_] at got
    subst keys
    simp only [List.mem_cons,ih tail_]
    constructor
    · rintro (rfl | ⟨w,mem,h⟩)
      · exact ⟨x,.inl rfl,head⟩
      · exact ⟨w,.inr mem,h⟩
    · rintro ⟨w,rfl|mem,eq⟩
      · exact .inl (Option.some.inj (eq.symm.trans head))
      · exact .inr ⟨w,mem,eq⟩

theorem written_keys {e : Expr} {style : Style α β} (got : written scope e style = some (.words keys tail_)) :
    ∃ op args subject xs, e = .call op args ∧ op.text = "in []" ∧ args.toList = subject :: xs ∧
      ∀ k, k ∈ keys ↔ ∃ item ∈ xs, constantMember? scope item = some k := by
  unfold written at got
  split at got
  · rename_i op args
    split at got
    · rename_i subject xs row
      split at got
      · rename_i end_ tag
        obtain ⟨_,h,eq⟩ := Option.bind_eq_some.mp got
        cases eq
        exact ⟨_,_,_,_,rfl,tag,row,fun _ => keys_mem _ h⟩
      · simp [Option.bind_eq_some] at got
      · simp [Option.bind_eq_some] at got
      · simp [Option.bind_eq_some] at got
      · contradiction
    · contradiction
  · contradiction

theorem written_bytes {e : Expr} {style : Style α β} (got : written scope e style = some (.bytes keys plan)) :
    ∃ op args subject t bytes, e = .call op args ∧ op.text = "in bytes" ∧ args.toList = [subject,.name t] ∧
      Core.ByteLiterals.decode t.text = .ok bytes ∧ keys = bytes.toList.map UInt8.toNat := by
  unfold written at got
  split at got
  · rename_i op args
    split at got
    · rename_i subject xs row
      split at got
      · simp [Option.bind_eq_some] at got
      · simp [Option.bind_eq_some] at got
      · simp [Option.bind_eq_some] at got
      · rename_i t layout tag
        cases h : Core.ByteLiterals.decode t.text with
        | error _ => simp [h,Except.toOption] at got
        | ok data =>
          simp [h,Except.toOption] at got
          exact ⟨_,_,_,_,_,rfl,tag,row,h,got.1.symm⟩
      · contradiction
    · contradiction
  · contradiction

end Vive.Compiler.Correspondence.Framed.Collection
