-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteProbe.Forward
import Vive.Core.Reference.Library.BytePool.Index.Model
import Vive.Core.Reference.Library.BytePool.Digest.Read

namespace Vive.Core.Reference.Library.BytePool.Index
open Machine Adapter

def Request.digest (x : Request) (v : Option Value) := #[x.probe.policy,x.probe.view,v]
def hash (x : Request) : Call :=
  {Digest.spec x.r with args:=x.digest none,out:=x.digest (word x.key.raw)}

def hash? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation hash p q) := do
  let sub ← Worker.find? p q 0 (Digest.certify? p)
  let c ← body? q (ByteProbe.callCode sub.name [1,2]) 0
  return ⟨sub.cert.cost.next.next,fun x => by
    rw [Cost.next_bound,Cost.next_bound]
    apply ByteProbe.transmits sub c.down (hash x).args (hash x).out x.r rfl rfl (Nat.le_refl _)
    change _ = x.digest (word (Spelling.ofQuery x.r).raw)
    rw [Spelling.digest];rfl⟩

end Vive.Core.Reference.Library.BytePool.Index
