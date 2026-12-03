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

theorem integer (body : Body q (Keys.Integer.code r) 3) : Related .order p q (.atom (.integer r)) := by
  intro pol m x y a b
  obtain ⟨fuel,ran⟩ := Keys.Integer.compare (p := p) (pol := pol) (m := m) body a b
  exact ⟨fuel,_,ran,IndexedSort.Rank.integerKeys _ _ (Keys.Integer.order r x y) (Keys.Integer.order r y x)⟩

theorem octet (worker : Target p) (call_ : Body worker.proc Keys.Octet.widenedCode 0)
    (body : Body q (Keys.Octet.code worker.name) 4) : Related .order p q (.atom .octet) := by
  rintro pol m _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  obtain ⟨fuel,_,_,_,ran,rfl,rfl,rfl⟩ := Keys.Octet.widen (pol := pol) (m := m) worker call_ body a b
  exact ⟨fuel,_,ran,IndexedSort.Rank.integerKeys _ _ (uint a.toUInt64 b.toUInt64) (uint b.toUInt64 a.toUInt64)⟩

def inspect [DecidableEq Instr] (p : Checked) (q : CheckedProc) (a : Atom) :
    Option (PLift (Related .order p q (.atom a))) :=
  match a with
  | .word => (body? q Words.code 2).map fun b => ⟨word b.down⟩
  | .integer r => (body? q (Keys.Integer.code r) 3).map fun b => ⟨integer b.down⟩
  | .octet => do
    let t ← target p q 4
    let child ← body? t.proc Keys.Octet.widenedCode 0
    let b ← body? q (Keys.Octet.code t.name) 4
    return ⟨octet t child.down b.down⟩

end Scalar.Compare

end ViveProofs.Libraries.StructuralKeys
