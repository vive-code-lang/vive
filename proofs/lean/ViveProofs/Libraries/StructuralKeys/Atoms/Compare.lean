-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Keys.Octet
import ViveProofs.Libraries.StructuralKeys.Relation

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

namespace Scalar.Compare

private theorem uint (a b : UInt64) : a ≤ b ↔ (a.toNat : Int) ≤ b.toNat := by
  rw [UInt64.le_iff_toNat_le]
  omega

theorem word (body : Body q Words.code 2) : Related .order p q (.atom .word) := by
  rintro pol m _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  obtain ⟨fuel,ran⟩ := Words.compare (p := p) (pol := pol) (m := m) body a b 1
  exact ⟨fuel,_,ran,IndexedSort.Rank.integerKeys _ _ (uint a b) (uint b a)⟩

def inspect [DecidableEq Instr] (p : Checked) (q : CheckedProc) (a : Atom) :
    Option (PLift (Related .order p q (.atom a))) :=
  match a with
  | .word => (body? q Words.code 2).map fun b => ⟨word b.down⟩
  | a => (body? q (Keys.Integer.code a.rep) 4).map fun b =>
    ⟨fun _ _ _ _ left right => Atom.compare (borrowed:=true) b.down left right⟩

end Scalar.Compare

end ViveProofs.Libraries.StructuralKeys
