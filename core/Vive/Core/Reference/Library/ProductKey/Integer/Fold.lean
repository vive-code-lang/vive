-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ProductKey.Integer.Model
import Vive.Core.Reference.Library.Body

namespace Vive.Core.Reference.Library.ProductKey.Integer
open ContentKey Machine
variable {d : IntDomain} (x : Integer d)

private def hashing (d : IntDomain) : List Instr :=
  [.step (.scalar 2 (.project 0 ⟨true,[]⟩)) 1 1,
   .step (.scalar 3 (convert d 2)) 2 2,
   .step (.bin .xor 1 (.reg 1) (.reg 3)) 3 3,
   .step (.bin .mul 1 (.reg 1) (.lit 1099511628211)) 4 4,.ret true]

private theorem hashes (h : Body q (hashing d) 2) (s : UInt64) :
    Returns p pol 5 (frame q (args x s)) m true (args x (Digest.update s x.bits)) m := by
  let raw := args x s ++ #[some x.stored,none]
  let row (v) := args x v ++ #[some x.stored,word x.bits]
  have get : runOp pol raw m (.scalar 3 (convert d 2))=.ok ⟨true,row s,m⟩ := encode x rfl
  rw [frame,entry_vacant_locals h.vacant]
  refine ⟨row (Digest.update s x.bits),?_,rfl⟩
  calc
    _ = run p pol q m 4 1 raw := step (ok:=true) (h.site 0) rfl
    _ = run p pol q m 3 2 (row s) := step (h.site 1) get
    _ = run p pol q m 2 3 (row (s ^^^ x.bits)) := step (ok:=true) (h.site 2) rfl
    _ = run p pol q m 1 4 (row (Digest.update s x.bits)) := step (ok:=true) (h.site 3) rfl
    _ = _ := ret (h.site 4)

def fold? [DecidableEq Instr] (d : IntDomain) (p : Checked) (q : CheckedProc) :
    Option (Folding (Integer d) p q) := do
  let c ← body? q (hashing d) 2
  return ⟨⟨5,0⟩,fun x s => hashes x c.down s⟩

end Vive.Core.Reference.Library.ProductKey.Integer
