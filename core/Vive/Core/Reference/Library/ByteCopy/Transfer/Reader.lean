-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCopy.Transfer.Loop

/-! The scalar paths have the same snapshot and refusal as the
    identity map. Their checked store commits the entire field. -/
namespace Vive.Core.Reference.Library.ByteCopy.Transfer
open Machine
def code (map : String) : List Instr :=
  [.step (.len 3 0) 1 1,.step (.cmp .eq (.reg 3) (.lit 8)) 2 6,
   .step (.byteLoad 4 0 (.lit 0) .u64le) 3 13,.step (.byteStore 1 (.lit 0) (.reg 4) .u64le) 4 13,
   .step (.set 2 (.reg 3)) 5 5,.ret true,.step (.cmp .eq (.reg 3) (.lit 4)) 7 11,
   .step (.byteLoad 5 0 (.lit 0) .u32le) 8 13,.step (.byteStore 1 (.lit 0) (.reg 5) .u32le) 9 13,
   .step (.set 2 (.reg 3)) 10 10,.ret true,.step (.call map [] [0,1,2] []) 12 13,.ret true,.ret false]
structure Copies (p : Checked) (q : CheckedProc) where
  map : Worker p (Bulk.Mapper p)
  body : Body q (code map.name) 3
def slots (r : Request) (count : Option Value := none) := r.args count ++ #[word r.n.toUInt64,none,none]

private def pc (wide : Bool) := if wide then 2 else 7
private def register (wide : Bool) := if wide then 4 else 5
private def layout (wide : Bool) : ByteLayout := if wide then .u64le else .u32le

private theorem scalar (h : Copies p q) (r : Request) (wide : Bool) (exact_ : (layout wide).bytes=r.n) :
    Returns p r.policy 4 ⟨q,pc wide,slots r⟩ r.mem r.spec.ok r.spec.out r.spec.final := by
  let field := layout wide
  let reg := register wide
  let read := r.src.wordAt r.mem 0 field
  let s := (slots r).set! reg (word read)
  have source : readByteView (slots r) 0 = .ok r.src := rfl
  have len : (0:UInt64).toNat + field.bytes ≤ r.src.length := by simp [field,exact_,Request.n]
  have load : runOp r.policy (slots r) r.mem (.byteLoad reg 0 (.lit 0) field) = .ok ⟨true,s,r.mem⟩ :=
    EqualFields.run_field source (i:=0) rfl len
  have dst : readByteView s 1 = .ok r.dst := by cases wide <;> rfl
  have value : readArg s (.reg reg) = .ok read := by cases wide <;> rfl
  have out := CopyBytes.store_field (idx:=.lit 0) (i:=0) (layout:=field) (policy:=r.policy) r.src r.dst dst
    (show readArg s (.lit 0)=.ok 0 from rfl) value r.writable
  have written : runOp r.policy s r.mem (.byteStore 1 (.lit 0) (.reg reg) field) =
      .ok ⟨r.ok,s,if r.ok then r.copied r.n else r.mem⟩ := by
    rw [out]
    simp only [field,exact_,Request.ok,Request.copied,Request.size]
    by_cases fits : r.n ≤ r.dst.length <;> simp [fits]
  have put : runOp r.policy s (r.copied r.n) (.set 2 (.reg 3)) =
      .ok ⟨true,s.set! 2 (word r.n.toUInt64),r.copied r.n⟩ := by cases wide <;> rfl
  have load_ : q.code[pc wide]? = some (.step (.byteLoad reg 0 (.lit 0) field) (pc wide+1) 13) := by
    cases wide <;> exact h.body.site _
  have save : q.code[pc wide+1]? = some (.step (.byteStore 1 (.lit 0) (.reg reg) field) (pc wide+2) 13) := by
    cases wide <;> exact h.body.site _
  have count : q.code[pc wide+2]? = some (.step (.set 2 (.reg 3)) (pc wide+3) (pc wide+3)) := by
    cases wide <;> exact h.body.site _
  have done : q.code[pc wide+3]? = some (.ret true) := by cases wide <;> exact h.body.site _
  cases ok : r.ok <;> simp only [Request.spec,ok,Bool.false_eq_true,↓reduceIte] at written ⊢
  · refine ⟨_,(step load_ load).trans ((step save written).trans (ret (h.body.site 13))),?_⟩
    cases wide <;> rfl
  · refine ⟨_,(step load_ load).trans ((step save written).trans ((step count put).trans (ret done))),?_⟩
    cases wide <;> rfl

private theorem Copies.bulk (h : Copies p q) (r : Request) :
    Returns p r.policy (11+8*r.spec.units+2) ⟨q,11,slots r⟩ r.mem r.spec.ok r.spec.out r.spec.final := by
  let count := if r.ok then word r.n.toUInt64 else none
  have site : q.code[11]?=some (.step (.call h.map.name [] [0,1,2] []) 12 13) := h.body.site 11
  have pass : ([0,1,2].map fun i => (slots r)[i]!).toArray = r.spec.args := rfl
  have rest : Returns p r.policy 1 ⟨q,if r.spec.ok then 12 else 13,slots r count⟩ r.spec.final
      r.spec.ok r.spec.out r.spec.final := by
    cases r.spec.ok
    · exact ⟨_,ret (h.body.site 13),rfl⟩
    · exact ⟨_,ret (h.body.site 12),rfl⟩
  exact h.map.call site pass (h.map.cert.executes r) (Nat.le_refl 3) rfl rest

private theorem test (r : Request) (n : UInt64) :
    runOp r.policy (slots r) r.mem (.cmp .eq (.reg 3) (.lit n)) =
      .ok ⟨decide (r.n=n.toNat),slots r,r.mem⟩ := by
  have eq : (r.n.toUInt64 == n)=decide (r.n=n.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' r.source]
  rw [←eq]; rfl

theorem Copies.executes (h : Copies p q) (r : Request) :
    r.spec.runs p q (16+8*r.spec.units) := by
  let first := r.args none ++ #[none,none,none]
  have len : runOp r.policy first r.mem (.len 3 0) = .ok ⟨true,slots r,r.mem⟩ := rfl
  have eight := test r 8
  have four := test r 4
  change _ = (.ok ⟨decide (r.n=8),slots r,r.mem⟩ : Result Effect) at eight
  change _ = (.ok ⟨decide (r.n=4),slots r,r.mem⟩ : Result Effect) at four
  unfold Adapter.Call.runs Machine.frame
  rw [entry_vacant_locals h.body.vacant]
  by_cases big : r.n=8
  · rw [decide_eq_true big] at eight
    have end_ : Returns p r.policy 4 ⟨q,2,slots r⟩ r.mem r.spec.ok r.spec.out r.spec.final :=
      scalar h r true big.symm
    exact ((end_.before (step (h.body.site 1) eight)).before (step (h.body.site 0) len)).extend (by omega)
  rw [decide_eq_false big] at eight
  have tail : Returns p r.policy (14+8*r.spec.units) ⟨q,6,slots r⟩ r.mem r.spec.ok r.spec.out r.spec.final := by
    by_cases little : r.n=4
    · rw [decide_eq_true little] at four
      have end_ : Returns p r.policy 4 ⟨q,7,slots r⟩ r.mem r.spec.ok r.spec.out r.spec.final :=
        scalar h r false little.symm
      exact (end_.before (step (h.body.site 6) four)).extend (by omega)
    · rw [decide_eq_false little] at four
      exact ((h.bulk r).before (step (h.body.site 6) four)).extend (by omega)
  exact ((tail.before (step (h.body.site 1) eight)).before (step (h.body.site 0) len)).extend (by omega)

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Copies p q) := do
  let worker ← Worker.find? p q 11 (Bulk.read? p)
  let b ← body? q (code worker.name) 3
  return ⟨worker,b.down⟩
def copy? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation Request.spec p q) := do
  let h ← read? p q
  return ⟨⟨16,8⟩,h.executes⟩
end Vive.Core.Reference.Library.ByteCopy.Transfer
