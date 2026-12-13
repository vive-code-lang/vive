-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Overwrite.Prepare

namespace Vive.Core.Reference.Library.BufferRepeat.Overwrite
open Machine
variable {p : Checked} {q : CheckedProc} {w : Bool} (h : Writes p q w) (r : Request w)
local notation "plan" => Plan.layout r h.stride
local notation "len" => Plan.initial plan

def Request.fixed (a : Plan) (v : Vars) : Vars :=
  {v with past := word r.stop.toUInt64, sum := word r.stop.toUInt64, size := word a.size}
def Request.starting (a : Plan) (v : Vars) :=
  (r.fixed a {v with flag := word a.flag}).slots r r.live

private theorem Writes.direct (v : Vars) (simple : (plan).direct) :
    run p r.policy q r.mem (fuel+2) 13 (r.starting plan v) =
      run p r.policy q r.mem fuel 18 (r.slots plan v len r.live) := by
  let s := r.starting plan v
  let t := r.slots plan v len r.live
  have update : s.set! 12 (word (r.dest len)) = t := rfl
  have size := (Plan.bounds r h.stride).2
  rw [if_pos simple] at size
  have pos : r.dest len = r.stop.toUInt64 := by rw [size]; rfl
  have assign : runOp r.policy s r.mem (.set 12 (.reg 5)) = .ok ⟨true,t,r.mem⟩ := by
    rw [←update,pos]; rfl
  exact (step (h.body.site 13) assign).trans (jump (h.body.site 14))

private theorem Writes.pattern (v : Vars) (bulk : ¬(plan).direct) :
    let width := (plan).size
    let t := {v with short := word (256 / width), rest := word (256 % width), target := word (unit (256 / width))}
    run p r.policy q r.mem (fuel+3) 15 (r.starting plan v) =
      run p r.policy q r.mem fuel 18 (r.slots plan t len r.live) := by
  let a := plan
  let n := unit (256 / a.size)
  let mid := {v with short := word (256 / a.size), rest := word (256 % a.size)}
  let next := {mid with target := word n}
  let s := r.starting a
  let done := r.slots a next a.initial r.live
  have val : a.initial = n.toNat := if_neg bulk
  have div : runOp r.policy (s v) r.mem (.divmod 13 14 (.lit 256) (.reg 6)) = .ok ⟨true,s mid,r.mem⟩ :=
    divide (x:=a.size) rfl (unit_ne h.stride)
  have keep : runOp r.policy (s mid) r.mem (.select .lt 15 (.lit 1) (.reg 13) (.reg 13) (.lit 1)) =
      .ok ⟨true,s next,r.mem⟩ := positive (x:=256/a.size) rfl
  have update : (s next).set! 12 (word (r.dest a.initial)) = done := rfl
  have add : runOp r.policy (s next) r.mem (.bin .add 12 (.reg 1) (.reg 15)) = .ok ⟨true,done,r.mem⟩ := by
    rw [←update,←r.dest_start,val,show n.toNat.toUInt64 = n by simp]; rfl
  exact (step (h.body.site 15) div).trans ((step (h.body.site 16) keep).trans (step (h.body.site 17) add))

theorem Writes.cursor (v : Vars) (safe : r.stop < 2^64) :
    Returns p r.policy (15*r.spec.units+32) ⟨q,11,r.starting plan v⟩ r.mem r.spec.ok r.spec.out r.spec.final := by
  let a := plan
  let next := {v with direct := word a.flag}
  let s := r.starting a
  have flag : runOp r.policy (s v) r.mem (.set 8 (.reg 9)) = .ok ⟨true,s next,r.mem⟩ := rfl
  have test : runOp r.policy (s next) r.mem (.cmp .eq (.reg 9) (.lit 0)) = .ok ⟨!a.direct,s next,r.mem⟩ := by
    rw [←a.zero_flag]; rfl
  by_cases simple : a.direct
  · simp only [simple,Bool.not_true] at test
    have rest := (h.storage r next safe).before (h.direct r next simple)
    exact ((rest.before (step (h.body.site 12) test)).before (step (h.body.site 11) flag)).extend (by omega)
  · simp only [Bool.eq_false_iff.mpr simple,Bool.not_false] at test
    let t := {next with short := word (256 / a.size), rest := word (256 % a.size), target := word (unit (256 / a.size))}
    have rest := (h.storage r t safe).before (h.pattern r next simple)
    exact (rest.before (step (h.body.site 12) test)).before (step (h.body.site 11) flag)

def Request.sized (a : Plan) (v : Vars) := (r.fixed a v).slots r r.live

private theorem Writes.select (v : Vars) (safe : r.stop < 2^64) :
    Returns p r.policy (15*r.spec.units+34) ⟨q,if (plan).direct then 8 else 10,r.sized plan v⟩
      r.mem r.spec.ok r.spec.out r.spec.final := by
  let s := r.sized plan v
  let t := r.starting plan v
  have set_ : runOp r.policy s r.mem (.set 9 (.lit (plan).flag)) = .ok ⟨true,t,r.mem⟩ := rfl
  have rest := h.cursor r v safe
  by_cases short : (plan).direct
  · rw [if_pos short]
    rw [Plan.flag,if_pos short] at set_
    exact (rest.before (jump (h.body.site 9))).before (step (h.body.site 8) set_)
  · rw [if_neg short]
    rw [Plan.flag,if_neg short] at set_
    exact (rest.before (step (h.body.site 10) set_)).extend (by omega)

theorem Writes.choose (v : Vars) (safe : r.stop < 2^64) :
    Returns p r.policy (15*r.spec.units+37) ⟨q,5,r.sized plan v⟩ r.mem r.spec.ok r.spec.out r.spec.final := by
  let a := plan
  let s := r.sized a v
  have isByte : runOp r.policy s r.mem (.cmp .eq (.reg 6) (.lit 1)) = .ok ⟨a.size == 1,s,r.mem⟩ := rfl
  by_cases byte : a.size = 1
  · have direct : (plan).direct := decide_eq_true (.inl byte)
    have rest := h.select r v safe
    rw [if_pos direct] at rest
    simp only [byte,beq_self_eq_true] at isByte
    exact (rest.before (step (h.body.site 5) isByte)).extend (by omega)
  · have no : (a.size == 1) = false := by simp [byte]
    rw [no] at isByte
    let next := {v with limit := word (2048 / a.size), remainder := word (2048 % a.size)}
    let t := r.sized a next
    have div : runOp r.policy s r.mem (.divmod 10 11 (.lit 2048) (.reg 6)) = .ok ⟨true,t,r.mem⟩ :=
      divide (x:=a.size) rfl (unit_ne h.stride)
    have threshold : a.direct = decide (r.count ≤ 2048 / a.size) := by
      change decide (a.size = 1 ∨ r.count ≤ 2048 / a.size) = _
      simp [byte]
    have short : runOp r.policy t r.mem (.cmp .le (.reg 2) (.reg 10)) = .ok ⟨a.direct,t,r.mem⟩ := by
      rw [threshold]; rfl
    have end_ := (h.select r next safe).before (step (h.body.site 7) short)
    exact (end_.before (step (h.body.site 6) div)).before (step (h.body.site 5) isByte)
end Vive.Core.Reference.Library.BufferRepeat.Overwrite
