-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Keys.Octet
import ViveProofs.Libraries.IndexedSort.Keys.Members
import ViveProofs.Libraries.IndexedSort.Keys.Integer

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

namespace Keys

def Key.arity : Key → Nat
  | .member _ _ tail => tail.arity+1
  | _ => 0

variable [DecidableEq Instr]

mutual
  /-- Verify the complete comparator for the supplied key, including
      its recursively generated field comparators. -/
  def inspect (p : Checked) (q : CheckedProc) (key : Key) (sh : ObjectShape) :
      Option (PLift (Means p q sh key.order)) :=
    match key,sh with
    | .word,.scalar .word => (body? q Words.code 2).map fun b => ⟨meansWord b.down⟩
    | .integer r,.scalar .octet => do
      if same : IntDomain.octet.rep = r then
        let t ← target p q 4
        let cmp ← body? t.proc Octet.widenedCode 0
        let b ← body? q (Octet.code t.name) 4
        return ⟨same ▸ Octet.means t cmp.down b.down⟩
      else none
    | .integer r,.scalar (.integer d) => do
      if same : d.rep = r then
        let b ← body? q (Integer.code d.rep) 3
        return ⟨same ▸ Integer.means b.down⟩
      else none
    | plan,.product width fs => do
      let n := plan.arity
      let stop := 4*n+1
      if beg : q.code[0]? = some (.step (.set 2 (.lit 1)) 1 1) ∧ VacantLocals q (2*n) ∧ q.code[stop]? = some (.ret true) then
        let pass ← follow p q width fs (2*n) stop beg.2.2 0 1 plan
        return ⟨pass.down.means beg.2.1 beg.1⟩
      else none
    | _,_ => none
  termination_by sizeOf key * 2 + 1
  decreasing_by simp

  def follow (p : Checked) (q : CheckedProc) (width : Nat) (fs : List ObjectShape) (n stop : Nat)
      (last : q.code[stop]? = some (.ret true)) (base pc : Nat) (key : Key) :
      Option (PLift (Cursor p q width fs n pc key)) :=
    match key with
    | .unit => if h : pc = stop then some ⟨Cursor.unit (h ▸ last)⟩ else none
    | .member i k tail => do
      let cmp ← target p q (pc+2)
      let .step _ cleanup rejected ← q.code[pc+2]? | none
      if h : base+1 < n ∧ Sites q cmp.name base i pc cleanup rejected stop then
        match shape : fs[i]? with
        | none => none
        | some child =>
          let proof ← inspect p cmp.proc k child
          let next ← follow p q width fs n stop last (base+2) (pc+4) tail
          return ⟨Cursor.cons cmp h.2 h.1 shape proof.down next.down last⟩
      else none
    | _ => none
  termination_by sizeOf key * 2
  decreasing_by all_goals simp_all; omega
end

end Keys

end ViveProofs.Libraries.IndexedSort
