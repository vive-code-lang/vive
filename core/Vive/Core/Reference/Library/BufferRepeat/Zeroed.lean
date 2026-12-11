-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Worker
import Vive.Core.Reference.Library.Call

/-! The standard library obtains zeroed bytes by calling the selected
    repetition worker with the original count and a zero octet. -/
namespace Vive.Core.Reference.Library.BufferRepeat

def zeroedCode (name : String) : List Instr := [
  .step (.set 3 (.reg 0)) 1 1,
  .step (.scalar 2 (.octetOfWord (.lit 0))) 2 2,
  .step (.call name [] [1,3,2] []) 3 4,
  .ret true, .ret false]

structure Zeroed (p : Checked) (q : CheckedProc) where
  target : Library.Worker p (fun q => PLift (BufferRepeat.Worker q false))
  body : Body q (zeroedCode target.name) 2

def zeroed? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Zeroed p q) := do
  let target ← Library.Worker.find? p q 2 (fun w => body? w (code false) 4)
  let ⟨body⟩ ← body? q (zeroedCode target.name) 2
  return ⟨target,body⟩

namespace Zeroed
variable {n : UInt64} {dst : Option Value}

def inputs (n : UInt64) (dst : Option Value) : Slots := #[word n,dst]
def ready (n : UInt64) (dst : Option Value) : Slots := #[word n,dst,some (.octet 0),word n]

private theorem copiedCount :
    runOp policy #[word n,dst,none,none] m (.set 3 (.reg 0)) = .ok ⟨true,#[word n,dst,none,word n],m⟩ := rfl

private theorem cleared :
    runOp policy #[word n,dst,none,word n] m (.scalar 2 (.octetOfWord (.lit 0))) = .ok ⟨true,ready n dst,m⟩ := rfl

theorem began (z : Zeroed p q) :
    Machine.exec p policy (fuel+2) (Machine.frame q (inputs n dst)) [] m = run p policy q m fuel 2 (ready n dst) := by
  change run p policy q m _ 0 (entrySlots q (inputs n dst)) = _
  rw [entry_vacant_locals z.body.vacant]
  change run p policy q m _ 0 #[word n,dst,none,none] = _
  rw [succeeds (z.body.site 0) copiedCount,succeeds (z.body.site 1) cleared]

theorem returned (z : Zeroed p q) :
    Returns p policy 1 ⟨q,if ok then 3 else 4,ready n dst⟩ m ok (inputs n dst) m := by
  cases ok
  · exact ⟨_,Library.ret (z.body.site 4),rfl⟩
  · exact ⟨_,Library.ret (z.body.site 3),rfl⟩

theorem returns (z : Zeroed p q) (req : Reference.request policy m n.toNat = (ok,after)) :
    Returns p policy (cost ok n+4) (Machine.frame q (inputs n dst)) m ok
      (inputs n (result dst ok n (.octet 0))) after := by
  have worker := z.target.cert.down.returns (p:=p) (dst:=dst) (v:=.octet 0) (by simp [Seed]) req
  have rest := z.returned (n:=n) (ok:=ok) (dst:=result dst ok n (.octet 0)) (policy:=policy) (m:=after)
  have call_ := z.target.call (s:=ready n dst) (z.body.site 2) rfl worker (Nat.le_refl 3) rfl rest
  exact call_.before z.began

theorem bounded (z : Zeroed p q) :
    let reply := Reference.request policy m n.toNat
    Returns p policy 395 (Machine.frame q (inputs n dst)) m reply.1
      (inputs n (result dst reply.1 n (.octet 0))) reply.2 :=
  (z.returns rfl).extend (Nat.add_le_add_right (cost_bound ..) 4)

end Zeroed
end Vive.Core.Reference.Library.BufferRepeat

