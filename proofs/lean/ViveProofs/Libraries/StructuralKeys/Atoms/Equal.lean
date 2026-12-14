-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Comparison
import ViveProofs.Libraries.IndexedSort.Keys.Octet
import ViveProofs.Libraries.StructuralKeys.Relation

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

namespace Scalar.Equal

def integerCode (r : IntRep) := Keys.Integer.equalCode r
def octetCode := integerCode IntDomain.octet.rep

theorem words (body : Body q WordVector.Comparison.equal.code 2) : Related .equality p q (.atom .word) := by
  rintro pol m _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  refine ⟨4,_,WordVector.Comparison.equal.compares body a b 1,?_⟩
  change bit (Atom.word.bits (.word a) == Atom.word.bits (.word b)) = bit ((Plan.atom .word).same (.word a) (.word b))
  simp only [Plan.same,bit,beq_iff_eq,Atom.bits_eq]

theorem integer (body : Body q (integerCode r) 3) : Related .equality p q (.atom (.integer r)) := by
  intro pol m x y left right
  obtain ⟨fuel,ran⟩ := Keys.Integer.equal (p:=p) (pol:=pol) (m:=m) (borrowed:=true) body left right
  exact ⟨fuel,_,ran,rfl⟩

theorem octet (body : Body q octetCode 3) : Related .equality p q (.atom .octet) :=
  (integer body).octet

def inspect [DecidableEq Instr] (p : Checked) (q : CheckedProc) (a : Atom) :
    Option (PLift (Related .equality p q (.atom a))) :=
  match a with
  | .word => (body? q WordVector.Comparison.equal.code 2).map fun b => ⟨words b.down⟩
  | .integer r => (body? q (integerCode r) 3).map fun b => ⟨integer b.down⟩
  | .octet => (body? q octetCode 3).map fun b => ⟨octet b.down⟩

end Scalar.Equal

end ViveProofs.Libraries.StructuralKeys
