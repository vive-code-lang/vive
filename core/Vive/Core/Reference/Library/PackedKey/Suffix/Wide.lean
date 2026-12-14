-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Suffix.Align

namespace Vive.Core.Reference.Library.PackedKey.Suffix
open Machine UTF8.Prefix
variable {r : Query} {p : Checked} {q : CheckedProc} (x : Area r) (h : Bound x.layout q)

include h in
theorem long (s : State) (large : 8≤r.len)
    (rest : ∀ s,Runs p r q x n 26 (word (joined r)) s dst) :
    Runs p r q x (n+4) 3 none s dst := by
  let i := r.len-8
  let a := {s with len:=word r.len.toUInt64}
  let b := {a with start:=word i.toUInt64}
  let f (s : State) := x.fill none s
  let d := x.layout.slot
  have len : runOp r.policy (f s) r.mem (.len (d 5) x.layout.src)=.ok ⟨true,f a,r.mem⟩ := by
    obtain ⟨l,t⟩:=x;cases l <;>rfl
  have sub : runOp r.policy (f a) r.mem (.bin .sub (d 6) (.reg (d 5)) (.lit 8))=
      .ok ⟨true,f b,r.mem⟩ := by
    unfold b;rw [show i.toUInt64=r.len.toUInt64-8 from UInt64.ofNat_sub large]
    obtain ⟨l,t⟩:=x;cases l <;>rfl
  have live : liveAt (f b) x.layout.src=.ok (.byteView r.view) := by obtain ⟨l,t⟩:=x;cases l <;>rfl
  have at_ : readArg (f b) (.reg (d 6))=.ok i.toUInt64 := by obtain ⟨l,t⟩:=x;cases l <;>rfl
  have load : runOp r.policy (f b) r.mem (.byteLoad (d 2) x.layout.src (.reg (d 6)) .u64be)=
      .ok ⟨true,x.fill (word (joined r)) b,r.mem⟩ := by
    rw [read r .u64be (f b) i (show r.len-8+8≤r.len by omega) live at_,joined,if_pos large]
    obtain ⟨l,t⟩:=x;cases l <;>rfl
  exact Returns.before (rest b) ((step (h 3 (by decide)) len).trans ((step (h 4 (by decide)) sub).trans
    ((step (h 5 (by decide)) load).trans (jump (h 6 (by decide))))))

end Vive.Core.Reference.Library.PackedKey.Suffix
