-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCopy.Window.Call

namespace Vive.Core.Reference.Library.ByteCopy.Window
open Machine
private def pc (wide : Bool) := if wide then 1 else 5
private def register (wide : Bool) := if wide then 5 else 6
private def layout (wide : Bool) : ByteLayout := if wide then .u64le else .u32le

private theorem scalar (h : Copies p q) (r : Request) (wide : Bool) (size : (layout wide).bytes=r.width) :
    Returns p r.policy 3 ⟨q,pc wide,slots r⟩ r.mem r.spec.ok r.spec.out r.spec.final := by
  let field := layout wide
  let reg := register wide
  let value := r.src.wordAt r.mem r.read.toNat field
  let s := (slots r).set! reg (word value)
  have load : q.code[pc wide]? = some (.step (.byteLoad reg 0 (.reg 2) field) (pc wide+1) 10) := by
    cases wide <;> exact h.body.site _
  have store : q.code[pc wide+1]? = some (.step (.byteStore 1 (.reg 3) (.reg reg) field) (pc wide+2) 10) := by
    cases wide <;> exact h.body.site _
  have done : q.code[pc wide+2]? = some (.ret true) := by cases wide <;> exact h.body.site _
  have source : readByteView (slots r) 0 = .ok r.src := rfl
  have index : readArg (slots r) (.reg 2) = .ok r.read := rfl
  have rd := EqualFields.checked_load (policy:=r.policy) (m:=r.mem) (layout:=field) (dst:=reg) source index
  by_cases inside : r.read.toNat+r.width ≤ r.src.length
  · have ok : r.read.toNat+field.bytes ≤ r.src.length := by simpa only [field,size] using inside
    simp only [decide_eq_true ok,↓reduceIte] at rd
    have target : readByteView s 1 = .ok r.dst := by cases wide <;> rfl
    have offset : readArg s (.reg 3) = .ok r.write := by cases wide <;> rfl
    have val : readArg s (.reg reg) = .ok value := by cases wide <;> rfl
    have wr := RepeatedStores.checked_store (policy:=r.policy) (m:=r.mem) (layout:=field) target offset val
    have fits : value ≤ field.maxValue := CopyBytes.value_fits ..
    have accepted : decide (r.write.toNat+field.bytes ≤ r.dst.length ∧ value ≤ field.maxValue ∧ r.dst.external) =
        r.ok := by simp [fits,r.writable,Request.ok,inside,show field.bytes = r.width from size]
    rw [accepted,r.snapshot field size] at wr
    cases result : r.ok <;> simp only [Request.spec,result,Bool.false_eq_true,↓reduceIte] at wr ⊢
    · refine ⟨_,(step load rd).trans ((step store wr).trans (ret (h.body.site 10))),?_⟩
      cases wide <;> rfl
    · refine ⟨_,(step load rd).trans ((step store wr).trans (ret done)),?_⟩
      cases wide <;> rfl
  · have no : ¬ r.read.toNat+field.bytes ≤ r.src.length := by simpa only [field,size] using inside
    simp only [decide_eq_false no,Bool.false_eq_true,↓reduceIte] at rd
    have refuse : r.ok=false := by simp [Request.ok,inside]
    simp only [Request.spec,refuse,Bool.false_eq_true,↓reduceIte]
    exact ⟨_,(step load rd).trans (ret (h.body.site 10)),rfl⟩

private theorem test (r : Request) (n : UInt64) :
    runOp r.policy (slots r) r.mem (.cmp .eq (.reg 4) (.lit n)) =
      .ok ⟨decide (r.width=n.toNat),slots r,r.mem⟩ := by
  have eq : (r.count == n) = decide (r.width=n.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [Request.width,UInt64.toNat_inj]
  rw [←eq]; rfl

theorem Copies.executes (h : Copies p q) (r : Request) :
    r.spec.runs p q (15+8*r.spec.units) := by
  have eight := test r 8
  have four := test r 4
  change _ = (.ok ⟨decide (r.width=8),slots r,r.mem⟩ : Result Effect) at eight
  change _ = (.ok ⟨decide (r.width=4),slots r,r.mem⟩ : Result Effect) at four
  unfold Adapter.Call.runs Machine.frame
  rw [entry_vacant_locals h.body.vacant]
  by_cases big : r.width=8
  · rw [decide_eq_true big] at eight
    have end_ : Returns p r.policy 3 ⟨q,1,slots r⟩ r.mem r.spec.ok r.spec.out r.spec.final :=
      scalar h r true big.symm
    exact (end_.before (step (h.body.site 0) eight)).extend (by omega)
  rw [decide_eq_false big] at eight
  have tail : Returns p r.policy (14+8*r.spec.units) ⟨q,4,slots r⟩ r.mem r.spec.ok r.spec.out r.spec.final := by
    by_cases little : r.width=4
    · rw [decide_eq_true little] at four
      have end_ : Returns p r.policy 3 ⟨q,5,slots r⟩ r.mem r.spec.ok r.spec.out r.spec.final :=
        scalar h r false little.symm
      exact (end_.before (step (h.body.site 4) four)).extend (by omega)
    · rw [decide_eq_false little] at four
      exact ((h.bulk r).before (step (h.body.site 4) four)).extend (by omega)
  exact (tail.before (step (h.body.site 0) eight)).extend (by omega)

def range? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation Request.spec p q) := do
  let worker ← Worker.find? p q 8 (Transfer.Bulk.read? p)
  let body ← body? q (code worker.name) 3
  let h : Copies p q := ⟨worker,body.down⟩
  return ⟨⟨15,8⟩,h.executes⟩
end Vive.Core.Reference.Library.ByteCopy.Window
