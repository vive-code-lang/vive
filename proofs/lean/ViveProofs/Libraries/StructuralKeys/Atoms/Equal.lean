-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Comparison
import ViveProofs.Libraries.IndexedSort.Keys.Octet
import ViveProofs.Libraries.StructuralKeys.Relation

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

namespace Scalar.Equal

theorem words (body : Body q WordVector.Comparison.equal.code 2) : Related .equality p q (.atom .word) := by
  rintro pol m _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  refine ⟨4,_,WordVector.Comparison.equal.compares body a b 1,?_⟩
  change bit (Atom.word.bits (.word a) == Atom.word.bits (.word b)) = bit ((Plan.atom .word).same (.word a) (.word b))
  simp only [Plan.same,bit,beq_iff_eq,Atom.bits_eq]

theorem related (body : Body q (Keys.Integer.equalCode a.rep) 3) : Related .equality p q (.atom a) := by
  intro pol m x y left right
  obtain ⟨fuel,ran⟩ := Atom.equal (p:=p) (pol:=pol) (m:=m) (borrowed:=true) body left right
  exact ⟨fuel,_,ran,rfl⟩

def inspect [DecidableEq Instr] (p : Checked) (q : CheckedProc) (a : Atom) :
    Option (PLift (Related .equality p q (.atom a))) :=
  match a with
  | .word => (body? q WordVector.Comparison.equal.code 2).map fun b => ⟨words b.down⟩
  | a => (body? q (Keys.Integer.equalCode a.rep) 3).map fun b => ⟨related b.down⟩

end Scalar.Equal

end ViveProofs.Libraries.StructuralKeys
