-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Insert.Reader
import Vive.Core.Reference.Library.WordVector.Insert.Buffer

/-! Instantiate the reserved insertion proof on word values. -/
namespace Vive.Core.Reference.Library.WordVector.Insert.Reserved
open Machine
abbrev Certificate := Collection.Dense.Insert.Certificate
def certify? [DecidableEq Instr] (proc : CheckedProc) := Collection.Dense.Insert.read? proc
def args (v : Buffer) (i x : UInt64) := #[some v.owner,word i,word x]
def output (v : Buffer) (i : UInt64) := #[some v.owner,word i,none]

theorem Certificate.inserts (c : Certificate q) (valid : v.Valid) (at_ : i.toNat ≤ v.len) (spare : v.len < v.cap) :
    Returns p policy (4*(v.len-i.toNat)+8) (frame q (args v i x)) m true (output (v.insert i.toNat x) i) m := by
  let r : Collection.Dense.Insert.Request :=
    ⟨v.cap,v.data,valid.fits,by rw [Buffer.data_size];exact valid.bound,i,.word x,policy,m⟩
  have run := Collection.Dense.Insert.Certificate.executes (p:=p) c r
  simp only [Collection.Dense.Insert.spec,r,↓reduceIte,Buffer.data_size,at_,spare,and_self,Adapter.Call.runs] at run
  simpa [args,output,Collection.Dense.Insert.slots,Collection.Dense.Insert.insertAt,Buffer.owner,Buffer.data,Buffer.insert,
    ←List.map_take,←List.map_drop,Nat.add_comm] using run
end Vive.Core.Reference.Library.WordVector.Insert.Reserved
