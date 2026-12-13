-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Cursor.Buffer
import Vive.Core.Reference.Library.BufferRepeat.Fill

/-! Project the reserved suffix contract onto the word-vector
    resize model. -/
namespace Vive.Core.Reference.Library.WordVector.Resize.Fill
open Machine
variable {v : Buffer} {n : UInt64}

abbrev Certificate (q : CheckedProc) := BufferRepeat.Fill.Worker q true
def certify? [DecidableEq Instr] := BufferRepeat.Fill.worker? true
def args (v : Buffer) (n b : UInt64) := #[some v.owner,word n,word b]

theorem Certificate.fills (c : Certificate q) (valid : v.Valid) (le : v.len ≤ n.toNat) (room : n.toNat ≤ v.cap) :
    Returns p policy (5*(n.toNat-v.len)+5) (frame q (args v n b)) m true
      (args (v.extend (List.replicate (n.toNat-v.len) b)) n b) m := by
  have h := BufferRepeat.Fill.Worker.fills (p:=p) (policy:=policy) (m:=m) (xs:=v.data) (v:=.word b)
    c (fun _=>⟨b,rfl⟩) valid.fits (by simpa using Nat.le_trans le room) room
  have cells (k : Nat) : (v.extend (List.replicate k b)).data = v.data ++ (List.replicate k (.word b)).toArray := by
    simp [Buffer.data,Buffer.extend,←List.append_toArray]
  simpa only [Buffer.data_size,BufferRepeat.Fill.args,BufferRepeat.args,args,Buffer.owner,Buffer.extend_cap,cells] using h
end Vive.Core.Reference.Library.WordVector.Resize.Fill
