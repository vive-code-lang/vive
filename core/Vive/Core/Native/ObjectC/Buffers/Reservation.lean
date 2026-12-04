-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Buffers.Shape

namespace Vive.Core.Native.ObjectC.Buffers
open Reference Reference.Library
variable {p : Checked} {policy : RunPolicy} {q : CheckedProc} {m : Memory}

abbrev fields (n : UInt64) (ok : Bool) : Slots := #[word n,if ok then word n else none]
abbrev start (n : UInt64) : Slots := fields n false
abbrev allowed (policy : RunPolicy) (m : Memory) (n : UInt64) := (Reference.request policy m n.toNat).1

private abbrev fresh (n : UInt64) : Slots := #[word n,none,none]
private abbrev stored (n : UInt64) (out : Option Value) : Slots := #[word n,out,some (.buffer n.toNat #[])]

private theorem init (n : UInt64) (h : Reference.request policy m n.toNat = (ok,next)) :
    runOp policy (fresh n) m (.init 2 (.reg 0)) =
      .ok ⟨ok,if ok then stored n none else fresh n,next⟩ := by
  rw [runOp]
  have input : readArg (fresh n) (.reg 0) = .ok n := rfl
  rw [input]
  cases ok <;> simp [h,bind,Except.bind] <;> rfl

private theorem capacity (n : UInt64) :
    runOp policy (stored n none) m (.capacity 1 2) = .ok ⟨true,stored n (word n),m⟩ := by
  have same : n.toNat.toUInt64 = n := by simp
  change Except.ok (Effect.mk true (stored n (word n.toNat.toUInt64)) m) = _
  rw [same]

theorem reserved (body : Body q reserveCode 1) (n : UInt64) :
    Returns p policy 4 (Machine.frame q (start n)) m (allowed policy m n)
      (fields n (allowed policy m n)) (finalMemory m n.toNat) := by
  rw [Machine.frame,entry_vacant_locals body.vacant]
  change Returns p policy 4 ⟨q,0,fresh n⟩ _ _ _ _
  obtain ⟨ok,next,answer⟩ : ∃ ok next,Reference.request policy m n.toNat = (ok,next) := ⟨_,_,rfl⟩
  have clean := released policy m n.toNat
  rw [answer] at clean
  rw [← clean,allowed,answer]
  cases ok with
  | false =>
    exact ⟨fresh n,(step (body.site 0) (init n answer)).trans (ret (body.site 4)),rfl⟩
  | true =>
    let after := release (.buffer n.toNat #[]) next
    let dst : Slots := #[word n,word n,none]
    refine ⟨dst,?_,rfl⟩
    calc
      _ = run p policy q next 3 1 (stored n none) := step (body.site 0) (init n answer)
      _ = run p policy q next 2 2 (stored n (word n)) := step (body.site 1) (capacity n)
      _ = run p policy q after 1 3 dst := step (ok := true) (body.site 2) rfl
      _ = _ := ret (body.site 3)

end Vive.Core.Native.ObjectC.Buffers
