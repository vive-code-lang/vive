-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Overwrite.Plan

namespace Vive.Core.Reference.Library.BufferRepeat.Overwrite
open Machine
variable {p : Checked} {q : CheckedProc} {w : Bool} (h : Writes p q w) (r : Request w) (a : Plan)

def Request.lap (v : Vars) (k : Nat) : Vars :=
  let n := chunk a k r.width
  { v with
    written := word k.toUInt64, todo := word (r.width-k).toUInt64,
    fit := word (min k (r.width-k)).toUInt64, width := word n.toUInt64,
    end_ := word (r.dest n), used := word (r.pattern k).size.toUInt64 }

include h in
theorem Writes.count (v : Vars) (good : r.ok) (left : k < r.width) :
    run p r.policy q r.after (fuel+7) 38 (r.header a v k) =
      run p r.policy q r.after fuel 45 (r.header a (r.lap a v k) k) := by
  let n := chunk a k r.width
  let s := fun f => r.header a f k
  let x := {v with written := word k.toUInt64}
  let y := {x with todo := word (r.width-k).toUInt64}
  let z := {y with fit := word (min k (r.width-k)).toUInt64}
  let u := {z with width := word n.toUInt64}
  let f := {u with end_ := word (r.dest n)}
  let g := r.lap a v k
  have room := Nat.le_of_lt left
  have limit := r.count.toNat_lt
  have small : k < UInt64.size := Nat.lt_trans left limit
  have test := r.test good room (Nat.le_refl r.width)
  rw [decide_eq_true left] at test
  have c : runOp r.policy (s v) r.after (.cmp .lt (.reg 12) (.reg 4)) = .ok ⟨true,s v,r.after⟩ := by
    rw [←test]; rfl
  have i : runOp r.policy (s v) r.after (.bin .sub 26 (.reg 12) (.reg 1)) = .ok ⟨true,s x,r.after⟩ := by
    unfold x
    rw [←r.filled]; rfl
  have j : runOp r.policy (s x) r.after (.bin .sub 27 (.reg 4) (.reg 12)) = .ok ⟨true,s y,r.after⟩ := by
    unfold y
    rw [←r.todo room]; rfl
  have fit : runOp r.policy (s y) r.after (.select .lt 28 (.reg 26) (.reg 27) (.reg 26) (.reg 27)) =
      .ok ⟨true,s z,r.after⟩ :=
    minimum (x:=k) (y:=r.width-k) rfl rfl small (Nat.lt_of_le_of_lt (Nat.sub_le ..) limit)
  have width : runOp r.policy (s z) r.after (.select .lt 25 (.reg 22) (.reg 28) (.reg 22) (.reg 28)) =
      .ok ⟨true,s u,r.after⟩ :=
    minimum (x:=a.span) (y:=min k (r.width-k)) rfl rfl (UInt64.toNat_lt _) (Nat.lt_of_le_of_lt (Nat.min_le_left ..) small)
  have stop : runOp r.policy (s u) r.after (.bin .add 29 (.reg 1) (.reg 25)) = .ok ⟨true,s f,r.after⟩ := by
    unfold f
    rw [←r.dest_start]; rfl
  have len : runOp r.policy (s f) r.after (.len 30 0) = .ok ⟨true,s g,r.after⟩ := rfl
  exact (step (h.body.site 38) c).trans ((step (h.body.site 39) i).trans ((step (h.body.site 40) j).trans
    ((step (h.body.site 41) fit).trans ((step (h.body.site 42) width).trans
      ((step (h.body.site 43) stop).trans (step (h.body.site 44) len))))))

private theorem Request.tailTest (good : r.ok) (left : k < r.width) :
    IR.Cmp.eq.eval (r.dest k) (r.pattern k).size.toUInt64 = decide r.trimmed := by
  rw [r.size good (Nat.le_of_lt left)]
  by_cases growth : r.trimmed
  · simp [growth,IR.Cmp.eval,Request.dest]
  · have used : r.live.size < 2^64 := Nat.lt_of_le_of_lt r.valid r.fit
    have before : r.start+k < r.live.size := by
      have : r.start+r.width ≤ r.live.size := Nat.le_of_not_gt growth
      omega
    have ne : r.dest k ≠ r.live.size.toUInt64 := by
      intro eq
      have same := congrArg UInt64.toNat eq
      rw [r.offset good (Nat.le_of_lt left),UInt64.toNat_ofNat_of_lt' used] at same
      omega
    simp [growth,IR.Cmp.eval,ne]

include h in
theorem Writes.portion (v : Vars) (good : r.ok) (started : 0 < k) (left : k < r.width) :
    let n := chunk a k r.width
    let next := r.lap a v k
    run p r.policy q r.after (fuel + if r.trimmed then 5 else 4) 45 (r.header a next k) =
      run p r.policy q r.after fuel 38 (r.header a next (k+n)) := by
  let n := chunk a k r.width
  let next := r.lap a v k
  let s := r.header a next k
  let t := r.slots a {next with span := word a.span.toUInt64} k (r.pattern (k+n))
  let u := r.header a next (k+n)
  obtain ⟨_,width,last⟩ := fits_chunk a started left
  have eq : runOp r.policy s r.after (.cmp .eq (.reg 12) (.reg 30)) =
      .ok ⟨decide r.trimmed,s,r.after⟩ := by rw [←r.tailTest good left]; rfl
  have begin_ : readArg s (.reg 1) = .ok r.first := rfl
  have end_ : readArg s (.reg 29) = .ok (r.dest n) := rfl
  have pos : readArg s (.reg 12) = .ok (r.dest k) := rfl
  have data : readBuffer s 0 = .ok (r.cap,r.pattern k) := rfl
  have address : (r.dest n).toNat = r.start+n := r.offset good (Nat.le_trans width (Nat.le_of_lt left))
  have change_ : s.set! 0 (some (.buffer r.cap (r.pattern (k+n)))) = t := rfl
  have next_ : t.set! 12 (word (r.dest (k+n))) = u := rfl
  have add : runOp r.policy t r.after (.bin .add 12 (.reg 12) (.reg 25)) = .ok ⟨true,u,r.after⟩ := by
    rw [←next_,←r.dest_add]; rfl
  have lap : run p r.policy q r.after (fuel+2) 49 t = run p r.policy q r.after fuel 38 u :=
    (step (h.body.site 49) add).trans (jump (h.body.site 50))
  change run p r.policy q r.after (fuel+_) 45 s = run p r.policy q r.after fuel 38 u
  by_cases extend : r.trimmed
  · rw [if_pos extend]
    rw [decide_eq_true extend] at eq
    have copied := r.extend good extend width last
    have put : runOp r.policy s r.after (.extendWithin 0 (.reg 1) (.reg 29)) = .ok ⟨true,t,r.after⟩ := by
      simp only [runOp,data,begin_,end_,bind,Except.bind,address]
      rw [copied]; exact congrArg (fun t => Except.ok (Effect.mk true t r.after)) change_
    exact (step (h.body.site 45) eq).trans ((step (h.body.site 46) put).trans ((jump (h.body.site 47)).trans lap))
  · rw [if_neg extend]
    rw [decide_eq_false extend] at eq
    have copied := r.copy good extend width last
    have put : runOp r.policy s r.after (.copyWithin 0 (.reg 1) (.reg 29) (.reg 12)) = .ok ⟨true,t,r.after⟩ := by
      simp only [runOp,data,begin_,end_,pos,bind,Except.bind,address,r.offset good (Nat.le_of_lt left)]
      rw [copied]; exact congrArg (fun t => Except.ok (Effect.mk true t r.after)) change_
    exact (step (h.body.site 45) eq).trans ((step (h.body.site 48) put).trans lap)
end Vive.Core.Reference.Library.BufferRepeat.Overwrite
