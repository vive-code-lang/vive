-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Atoms.Compare
import ViveProofs.Libraries.StructuralKeys.Atoms.Equal
import ViveProofs.Libraries.StructuralKeys.Owners.Compare
import Vive.Core.Reference.Library.OwnerKey.Equal

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

theorem Owner.equal (cert : OwnerKey.Equal.Certificate q) (initial : UInt64) :
    RelatedFrom initial .equality p q .owner := by
  rintro pol m _ _ ⟨u,xs,rfl,a⟩ ⟨v,ys,rfl,b⟩
  refine ⟨_,_,cert.compares ⟨u,xs,a⟩ ⟨v,ys,b⟩ initial,?_⟩
  simp [Answer,OwnerKey.Key.same,bit,Plan.same,cells]

def Plan.arity : Plan → Nat
  | .field _ _ tail => tail.arity+1
  | _ => 0

variable [DecidableEq Instr]

mutual
  /-- Verify an ordinary paired traversal, following the actual call at
      each field and handling both ways of leaving a comparison block. -/
  def relate (p : Checked) (q : CheckedProc) (op : Relation) (plan : Plan) :
      Option (PLift (Related op p q plan)) :=
    match plan,op with
    | .atom a,.order => Scalar.Compare.inspect p q a
    | .atom a,.equality => Scalar.Equal.inspect p q a
    | .owner,.order => (body? q Owner.Compare.code 4).map fun b => ⟨Owner.Compare.related b.down⟩
    | .owner,.equality => (OwnerKey.Equal.certify? q).map fun b => ⟨Owner.equal b.down 1⟩
    | key,which => do
      let n := key.arity
      let stop := 4*n+1
      if beg : q.code[0]? = some (.step (.set 2 (.lit 1)) 1 1) ∧ VacantLocals q (2*n) ∧ q.code[stop]? = some (.ret true) then
        let pass ← follow p q which (2*n) stop beg.2.2 0 1 key
        return ⟨pass.down.related beg.2.1 beg.1⟩
      else none
  termination_by sizeOf plan * 2 + 1
  decreasing_by simp

  def follow (p : Checked) (q : CheckedProc) (op : Relation) (n stop : Nat)
      (last : q.code[stop]? = some (.ret true)) (base pc : Nat) (plan : Plan) :
      Option (PLift (Cursor op p q n pc plan)) :=
    match plan with
    | .empty => if h : pc = stop then some ⟨Cursor.empty (h ▸ last)⟩ else none
    | .field idx child tail => do
      let cmp ← target p q (pc+2)
      let .step _ cleanup rejected ← q.code[pc+2]? | none
      if h : base+1 < n ∧ Keys.Sites q cmp.name base idx pc cleanup rejected stop then
        let proof ← relate p cmp.proc op child
        let next ← follow p q op n stop last (base+2) (pc+4) tail
        return ⟨Cursor.cons cmp h.2 h.1 proof.down next.down last⟩
      else none
    | _ => none
  termination_by sizeOf plan * 2
  decreasing_by all_goals simp; omega
end

end ViveProofs.Libraries.StructuralKeys
