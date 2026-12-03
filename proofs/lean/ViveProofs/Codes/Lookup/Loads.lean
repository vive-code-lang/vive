-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Execution

namespace ViveProofs.Codes.Lookup

open Vive.Core Reference

variable (k : Kernel p q) {a : Input} {s : Locals}

theorem Kernel.rebase {patch : Locals → Locals} (next : ∀ t, Ends k a pc (patch t) value)
    (saved : slots a (patch s) = slots a s) : Ends k a pc s value := by
  have h := next s
  unfold Ends at h
  rw [saved] at h
  exact h

theorem half {n : Nat} (fit : n < UInt64.size) : (n.toUInt64 >>> 1) = (n/2).toUInt64 := by
  apply UInt64.toNat_inj.mp
  have small : n/2 < UInt64.size := by omega
  simp [UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow,UInt64.toNat_ofNat_of_lt' fit,UInt64.toNat_ofNat_of_lt' small]

theorem Kernel.byte (site : q.code[pc]? = some (.step (.byteLoad dst 0 arg .u8) next 82))
    (j : Nat) (pos : readArg (slots a s) arg = .ok j.toUInt64) (bound : j < a.len)
    (write : ∀ w, (slots a s).set! dst (Library.word w) = slots a (s.put dst w))
    (rest : Ends k a next (s.put dst a.data[j]!.toUInt64) val) :
    Ends k a pc s val := by
  apply k.write site dst _ _ rest
  rw [Library.Bytes.load a.sized bound (show readByteView (slots a s) 0 = .ok a.view from rfl) pos]
  unfold Input.data
  rw [contents_at bound,write]

theorem Kernel.wide (site : q.code[pc]? = some (.step (.byteLoad dst 0 arg .u64be) next 82))
    (j : Nat) (pos : readArg (slots a s) arg = .ok j.toUInt64) (bound : j+8 ≤ a.len)
    (write : ∀ w, (slots a s).set! dst (Library.word w) = slots a (s.put dst w))
    (rest : Ends k a next (s.put dst (word ((a.data.drop j).take 8))) val) :
    Ends k a pc s val := by
  refine k.write site dst _ ?_ rest
  have read : readByteView (slots a s) 0 = .ok a.view := rfl
  have num : j.toUInt64.toNat = j := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega : j ≤ a.len) a.sized)
  have room : ¬j + 8 > a.view.length := Nat.not_lt_of_le bound
  simp only [runOp,read,pos,num,ByteLayout.bytes,room,↓reduceIte,bind,pure,Except.bind,Except.pure]
  rw [Lookup.wide,Input.data,read_segment bound]
  exact congrArg (fun t => Except.ok (Reference.Effect.mk true t a.mem)) (write _)

end ViveProofs.Codes.Lookup
