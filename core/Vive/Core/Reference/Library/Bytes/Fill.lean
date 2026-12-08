-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Model
import Vive.Core.Reference.Library.Bytes.Paint
import Vive.Core.Reference.Library.Body
import Vive.Core.Reference.Library.Adapter.Proof

/-! The authored Surface fill loop. After i iterations, exactly the
    first i bytes of the selected view have the requested value. -/
namespace Vive.Core.Reference.Library.Bytes
open Machine Interleaving

namespace Fill

private def code : List Instr :=
  [.step (.set 6 (.reg 1)) 1 1,
   .step (.cmp .le (.reg 1) (.lit 255)) 2 11,
   .step (.len 3 0) 3 3,
   .step (.set 4 (.reg 3)) 4 4,
   .step (.set 5 (.lit 0)) 5 5,
   .step (.cmp .lt (.reg 5) (.reg 3)) 6 9,
   .step (.byteStore 0 (.reg 5) (.reg 1) .u8) 7 11,
   .step (.bin .add 5 (.reg 5) (.lit 1)) 8 8,
   .jump 5,
   .step (.set 2 (.reg 3)) 10 10,
   .ret true, .ret false]

abbrev Certificate (proc : CheckedProc) := Body proc code 4

def certify? [DecidableEq Instr] (proc : CheckedProc) : Option (PLift (Certificate proc)) :=
  body? proc code 4

def inputs (v : ByteView) (b : UInt64) : Slots := #[view v,word b,none]
def outputs (v : ByteView) (b : UInt64) : Slots := #[view v,word b,word v.length.toUInt64]
def steps (v : ByteView) := 4*v.length + 8

private def entered (v : ByteView) (b : UInt64) : Slots := #[view v,word b,none,none,none,none,word b]
private def work (v : ByteView) (b : UInt64) (i : Nat) : Slots :=
  #[view v,word b,none,word v.length.toUInt64,word v.length.toUInt64,word i.toUInt64,word b]

private theorem guard (k : Certificate proc) (v : ByteView) (b : UInt64) :
    exec p policy (n+2) (frame proc (inputs v b)) [] mem =
      run p policy proc mem n (if b ≤ 255 then 2 else 11) (entered v b) := by
  rw [frame,entry_vacant_locals k.vacant]
  calc
    _ = run p policy proc mem (n+1) 1 (entered v b) := step (ok := true) (k.site 0) rfl
    _ = run p policy proc mem n (if IR.Cmp.le.eval b 255 then 2 else 11) (entered v b) := step (k.site 1) rfl
    _ = _ := by simp [IR.Cmp.eval]

private theorem setup (k : Certificate proc) (v : ByteView) (b : UInt8) :
    exec p policy (n+5) (frame proc (inputs v b.toUInt64)) [] mem =
      run p policy proc mem n 5 (work v b.toUInt64 0) := by
  let a := (entered v b.toUInt64).set! 3 (word v.length.toUInt64)
  let c := a.set! 4 (word v.length.toUInt64)
  calc
    _ = run p policy proc mem (n+3) 2 (entered v b.toUInt64) := by
      rw [guard k,if_pos (byte_fits b)]
    _ = run p policy proc mem (n+2) 3 a := step (ok := true) (k.site 2) rfl
    _ = run p policy proc mem (n+1) 4 c := step (ok := true) (k.site 3) rfl
    _ = _ := step (ok := true) (k.site 4) rfl

private theorem lap (k : Certificate proc) (ext : v.external) (size : sized v) (hit : i < v.length) (b : UInt8) :
    run p policy proc mem (n+4) 5 (work v b.toUInt64 i) =
      run p policy proc (write mem v i b) n 5 (work v b.toUInt64 (i+1)) := by
  have cmp : IR.Cmp.lt.eval i.toUInt64 v.length.toUInt64 = true := by
    simp [cmp_lt (Nat.lt_trans hit size) size,hit]
  have inc : (i+1).toUInt64 = IR.Bin.add.eval i.toUInt64 1 := by simp [IR.Bin.eval]
  calc
    _ = run p policy proc mem (n+3) 6 (work v b.toUInt64 i) := step (ok := true) (k.site 5) (by rw [←cmp]; rfl)
    _ = run p policy proc (write mem v i b) (n+2) 7 (work v b.toUInt64 i) :=
      step (ok := true) (k.site 6) (store size hit rfl rfl rfl ext)
    _ = run p policy proc (write mem v i b) (n+1) 8 (work v b.toUInt64 (i+1)) :=
      step (ok := true) (k.site 7) (by unfold work; rw [inc]; rfl)
    _ = _ := jump (k.site 8)

private theorem done (k : Certificate proc) (v : ByteView) (b : UInt64) :
    Returns p policy 3 ⟨proc,5,work v b v.length⟩ mem true (outputs v b) mem := by
  let f := (work v b v.length).set! 2 (word v.length.toUInt64)
  have test : IR.Cmp.lt.eval v.length.toUInt64 v.length.toUInt64 = false := by simp [IR.Cmp.eval]
  refine ⟨f,?_,rfl⟩
  calc
    _ = run p policy proc mem 2 9 (work v b v.length) := step (ok := false) (k.site 5) (by rw [←test]; rfl)
    _ = run p policy proc mem 1 10 f := step (ok := true) (k.site 9) rfl
    _ = _ := ret (k.site 10)

private def stage (v : ByteView) (m : Memory) (b : UInt8) (i j : Nat) :=
  if j < i then b else byte m v j

private theorem loop (k : Certificate proc) (valid : Backed mem v) (ext : v.external) (size : sized v) (b : UInt8)
    (left : Nat) (end_ : i+left = v.length) (partial_ : Edited v mem current (stage v mem b i)) :
    ∃ final, Edited v mem final (fun _ => b) ∧
      Returns p policy (4*left+3) ⟨proc,5,work v b.toUInt64 i⟩ current true (outputs v b.toUInt64) final := by
  induction left generalizing current i with
  | zero =>
    have eq : i = v.length := by omega
    subst i
    exact ⟨current,partial_.agrees (fun _ inside => if_pos inside),done k _ _⟩
  | succ n ih =>
    have inside : i < v.length := by omega
    have next : Edited v mem (write current v i b) (stage v mem b (i+1)) := by
      apply (partial_.write (valid.nonempty inside) inside b ext).agrees
      intro j _
      simp only [stage]
      split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)
    obtain ⟨final,updated,slots,ran,pref⟩ := ih (by omega) next
    refine ⟨final,updated,slots,?_,pref⟩
    exact (lap k ext size inside b).trans ran

/-- Every selected byte is set to the input; all other bytes and
    allocator state stay fixed. The returned word is the selected length. -/
theorem Certificate.forView (k : Certificate proc) (valid : Backed mem v) (ext : v.external) (size : sized v) (b : UInt8) :
    ∃ final, Edited v mem final (fun _ => b) ∧
      Returns p policy (steps v) (frame proc (inputs v b.toUInt64)) mem true (outputs v b.toUInt64) final := by
  obtain ⟨final,updated,slots,ran,pref⟩ := loop (p := p) (policy := policy) k valid ext size b v.length
    (i := 0) (by omega) ((Edited.same v mem).agrees (by simp [stage]))
  exact ⟨final,updated,slots,(setup k v b).trans ran,pref⟩

theorem Certificate.fills (k : Certificate proc) (valid : valid mem v) (ext : v.external) (size : sized v) (b : UInt8) :
    ∃ final, Edited v mem final (fun _ => b) ∧
      Returns p policy (steps v) (frame proc (inputs v b.toUInt64)) mem true (outputs v b.toUInt64) final :=
  k.forView (.inr valid) ext size b

/-- A word outside the Byte domain refuses before accessing any element,
    regardless of the view length or memory. -/
theorem Certificate.rejects (k : Certificate proc) (v : ByteView) (bad : ¬b ≤ 255) :
    Returns p policy 3 (frame proc (inputs v b)) mem false (inputs v b) mem ∧
      Adapter.Preflight policy (frame proc (inputs v b)) mem := by
  constructor
  · refine ⟨entered v b, ?_, rfl⟩
    rw [guard (n := 1) k,if_neg bad]
    exact ret (k.site 11)
  rw [frame,entry_vacant_locals k.vacant]
  have test : IR.Cmp.le.eval b 255 = false := by simp [IR.Cmp.eval,bad]
  apply Adapter.Preflight.step (ok := true) (t := entered v b) (m' := mem) (k.site 0) rfl rfl
  exact .step (ok := false) (t := entered v b) (m' := mem) (k.site 1) rfl (by rw [←test]; rfl) (.ret (k.site 11))

end Fill
end Vive.Core.Reference.Library.Bytes
