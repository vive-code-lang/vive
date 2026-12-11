-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Methods.Frame

/-! A statically bound implementation has the same frame as the
    method, after instantiation and positional normalization of loans. -/
namespace ViveProofs.Packages.Resolution
open Vive.Core Methods

private def compareLoans : LoanOrigin Nat → LoanOrigin Nat → Bool
  | .exact a p,.exact b q => a == b && p == q
  | .alternatives a b xs,.alternatives c d ys => a == c && (b == d && xs == ys)
  | .product a b,.product c d => a == c && b == d
  | _,_ => false

private theorem loans (x y : LoanOrigin Nat) : (x == y) = compareLoans x y := by
  cases x <;> cases y <;> rfl

private instance : LawfulBEq (LoanOrigin Nat) where
  rfl := by
    intro x
    cases x <;> simp [loans,compareLoans]
  eq_of_beq := by
    intro x y eq
    cases x <;> cases y <;> simp [loans,compareLoans] at eq <;> simp_all

private instance : LawfulBEq Formal where
  rfl := by
    rintro ⟨t,e,y,n,v,o,b⟩
    change (t==t && (e==e && (y==y && (n==n && (v==v && (o==o && b==b)))))) = true
    simp
  eq_of_beq := by
    rintro ⟨t,e,y,n,v,o,b⟩ ⟨t',e',y',n',v',o',b'⟩ eq
    change (t==t' && (e==e' && (y==y' && (n==n' && (v==v' && (o==o' && b==b')))))) = true at eq
    simpa [and_assoc] using eq

private instance : LawfulBEq IR.Grants where
  rfl := by
    rintro ⟨ends,p,t⟩
    change (ends==ends && (p==p && t==t)) = true
    simp
  eq_of_beq := by
    rintro ⟨ends,p,t⟩ ⟨ends',p',t'⟩ eq
    change (ends==ends' && (p==p' && t==t')) = true at eq
    simpa [and_assoc] using eq

private theorem compare_slots (xs ys : List Slot) (f g : Slot → Formal) :
    xs.isEqv ys (fun x y => f x == g y) = (xs.map f == ys.map g) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => rw [List.isEqv_cons₂, ih]; rfl

theorem frame_iff (m dest : Proc) (bindings) :
    sameFrame m bindings dest ↔ formals m bindings = formals dest [] ∧ m.capabilities = dest.capabilities := by
  simp only [sameFrame, compare_slots]
  change (formals m bindings == formals dest [] && _ && _ && _) ↔ _
  cases m.capabilities; cases dest.capabilities
  simp [and_assoc]

end ViveProofs.Packages.Resolution
