-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Scope

/-! A floating register has a declared IEEE precision. A
    precision conversion reads the opposite precision. -/
namespace ViveProofs.CoreSyntax.StorageOp.Floating
open Vive.Core
open Check (OperandScope)
open SystemOp (Typed)
open Vive.IEEE (Precision)

theorem float_iff : (s : OperandScope).float n = .ok (i,p) ↔ Typed s n (.fp p) i := by
  constructor
  · intro ok
    obtain ⟨j,index,rest⟩ := Header.bind_iff.mp ok
    split at rest
    · cases rest; exact ⟨index,by assumption⟩
    · cases rest
  · rintro ⟨hit,eq⟩
    refine Header.bind_iff.mpr ⟨i,hit,?_⟩
    rw [eq]; rfl

def Convert (s : OperandScope) (dst : Precision) (target : Nat) (name : String) (out : Op) :=
  ∃ j src, Typed s name (.fp src) j ∧ dst ≠ src ∧ .scalar target (.convert src dst j) = out

private theorem different {p q : Precision} : (p == q) = false ↔ p ≠ q := by
  cases p <;> cases q <;> decide

theorem convert_iff : (do
    let (j,q) ← (s : OperandScope).float name
    if p == q then throw "fp.convert requires two different precisions"
    let value ← pure (ScalarOp.convert q p j)
    pure (Operation.scalar target value)) = .ok r ↔ Convert s p target name r := by
  constructor
  · intro ok
    obtain ⟨⟨j,q⟩,src,rest⟩ := Header.bind_iff.mp ok
    dsimp only at rest
    split at rest
    · cases rest
    · rename_i diff
      exact ⟨j,q,float_iff.mp src,different.mp (Bool.eq_false_iff.mpr diff),Except.ok.inj rest⟩
  · rintro ⟨j,q,t,ne,rfl⟩
    simp [float_iff.mpr t,different.mpr ne,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.StorageOp.Floating
