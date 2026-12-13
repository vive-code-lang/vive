-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCopy.Transfer.Map

namespace Vive.Core.Reference.Library.ByteCopy.Transfer.Bulk
open Machine
variable {p : Checked} {q : CheckedProc} (h : Mapper p q) (r : Request)

def sample (r : Request) (i : Nat) := r.src.wordAt (r.copied i) i .u8
def cell (r : Request) (i : Nat) := word (sample r i)
def pending (r : Request) (i : Nat) := stage r (i+1) i (cell r i)

private theorem hasNext (inside : i ≤ r.n) :
    runOp r.policy (header r i last) (r.copied i) (.cmp .lt (.reg 6) (.reg 3)) =
      .ok ⟨decide (i<r.n),header r i last,r.copied i⟩ := by
  rw [←cmp_lt (Nat.lt_of_le_of_lt inside r.source) r.source]; rfl

include h in
theorem Mapper.read (more : i<r.n) :
    run p r.policy q (r.copied i) (fuel+3) 8 (header r i last) =
      run p r.policy q (r.copied i) fuel 11 (pending r i) := by
  let m := r.copied i
  let s := header r i last
  let b := header r i (cell r i)
  have case_ := hasNext (last:=last) r (Nat.le_of_lt more)
  rw [decide_eq_true more] at case_
  have byte : runOp r.policy s m (.byteLoad 8 0 (.reg 6) .u8) = .ok ⟨true,b,m⟩ := by
    have view : readByteView s 0=.ok r.src := rfl
    have k : readArg s (.reg 6)=.ok i.toUInt64 := rfl
    have eq : i.toUInt64.toNat=i := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans more r.source)
    rw [EqualFields.run_field view k (by rw [eq]; exact more),eq]
    rfl
  have advance : runOp r.policy b m (.bin .add 6 (.reg 6) (.lit 1)) = .ok ⟨true,pending r i,m⟩ := by
    unfold pending stage
    rw [show (i+1).toUInt64=i.toUInt64+1 by simp]
    rfl
  rw [step (h.body.site 8) case_,if_pos rfl,step (h.body.site 9) byte,if_pos rfl,
    step (h.body.site 10) advance,if_pos rfl]

include h in
theorem Mapper.write (ok : r.ok) (more : i < r.n) :
    run p r.policy q (r.copied i) (fuel+3) 12 (pending r i) =
      run p r.policy q (r.copied (i+1)) fuel 8 (header r (i+1) (cell r i)) := by
  let s := pending r i
  let m := r.copied i
  let final := r.copied (i+1)
  have store : runOp r.policy s m (.byteStore 1 (.reg 7) (.reg 8) .u8) = .ok ⟨true,s,final⟩ := by
    have view : readByteView s 1 = .ok r.dst := rfl
    have k : readArg s (.reg 7) = .ok i.toUInt64 := rfl
    have eq : i.toUInt64.toNat=i := UInt64.toNat_ofNat_of_lt' (Nat.lt_trans more r.source)
    have raw : readArg s (.reg 8) = .ok (r.src.wordAt m i.toUInt64.toNat .u8) := by rw [eq]; rfl
    have le : i+ByteLayout.u8.bytes ≤ r.dst.length := Nat.le_trans more (of_decide_eq_true ok)
    rw [CopyBytes.store_field _ _ view k raw r.writable,eq,if_pos le]
    exact congrArg (fun mem => (.ok ⟨true,s,mem⟩ : Result Effect)) (r.next ok more)
  have advance : runOp r.policy s final (.bin .add 7 (.reg 7) (.lit 1)) =
      .ok ⟨true,header r (i+1) (cell r i),final⟩ := by
    unfold s pending header stage
    rw [show (i+1).toUInt64=i.toUInt64+1 by simp]
    rfl
  rw [step (h.body.site 12) store,if_pos rfl,
    step (h.body.site 13) advance,if_pos rfl,jump (h.body.site 14)]

include h

private theorem Mapper.resume (tail : Returns p r.policy fuel ⟨q,12,pending r i⟩ (r.copied i) ok out final) :
    Returns p r.policy (2+fuel) ⟨q,11,pending r i⟩ (r.copied i) ok out final := by
  let s := pending r i
  let a := #[cell r i]
  have site : q.code[11]? = some (.step (.call h.identity.name [] [8] []) 12 17) := h.body.site 11
  have pass : ([8].map fun j => s[j]!).toArray = a := rfl
  have body : Returns p r.policy 1 (Machine.frame h.identity.proc a) (r.copied i) true a (r.copied i) := by
    rw [Machine.frame,entry_vacant_locals h.identity.cert.down.vacant]
    exact ⟨_,ret (h.identity.cert.down.site 0),rfl⟩
  exact h.identity.call site pass body (Nat.le_refl 1) rfl tail

/-- At the header both cursors equal the number of bytes committed. -/
private theorem Mapper.walk (ok : r.ok) (sum : i+d = r.n) :
    Returns p r.policy (8*d+3) ⟨q,8,header r i last⟩ (r.copied i) true
      (r.args (length_ r)) (r.copied r.n) := by
  induction d generalizing i last with
  | zero =>
    have eq : i=r.n := by omega
    subst i
    let s := header r r.n last
    have done := hasNext (last:=last) r (Nat.le_refl r.n)
    rw [decide_eq_false (Nat.lt_irrefl _)] at done
    have out : runOp r.policy s (r.copied r.n) (.set 2 (.reg 7)) =
        .ok ⟨true,s.set! 2 (length_ r),r.copied r.n⟩ := rfl
    exact ⟨_,(step (h.body.site 8) done).trans ((step (h.body.site 15) out).trans (ret (h.body.site 16))),rfl⟩
  | succ d ih =>
    have more : i<r.n := by omega
    have tail := ih (i:=i+1) (last:=cell r i) (by omega)
    have place := tail.before (h.write r ok more)
    have all := (h.resume r place).before (h.read (last:=last) r more)
    exact all.extend (by omega)

theorem Mapper.executes : r.spec.runs p q (11+8*r.spec.units) := by
  cases ok : r.ok <;> simp only [Adapter.Call.runs,Request.spec,ok,Bool.false_eq_true,↓reduceIte]
  · have begin_ := h.enter r (fuel:=1)
    simp only [ok,Bool.false_eq_true,↓reduceIte] at begin_
    have stop : Returns p r.policy 1 ⟨q,17,ready r⟩ r.mem false (r.args none) r.mem :=
      ⟨_,ret (h.body.site 17),rfl⟩
    exact (stop.before begin_).extend (by decide)
  · let start := slots r (word 0) none none
    have read : runOp r.policy (ready r) r.mem (.set 6 (.lit 0)) = .ok ⟨true,start,r.mem⟩ := rfl
    have written : runOp r.policy start r.mem (.set 7 (.lit 0)) = .ok ⟨true,header r 0 none,r.mem⟩ := rfl
    have rest := h.walk r (i:=0) (d:=r.n) (last:=none) ok (Nat.zero_add r.n)
    rw [r.empty] at rest
    have begin_ := h.enter r (fuel:=8*r.n+5)
    rw [if_pos ok] at begin_
    exact (((rest.before (step (h.body.site 7) written)).before (step (h.body.site 6) read)).before begin_).extend
      (by omega)

omit h

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Mapper p q) := do
  let worker ← Worker.find? p q 11 (fun g => body? g [.ret true] 0)
  let b ← body? q (code worker.name) 7
  return ⟨worker,b.down⟩

def bulk? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation Request.spec p q) := do
  let c ← read? p q
  return ⟨⟨11,8⟩,c.executes⟩
end Vive.Core.Reference.Library.ByteCopy.Transfer.Bulk
