-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Ascii.Frames

namespace Vive.Core.Reference.Library.PackedKey.Ascii
open Adapter
private def ends (r : Given k) (s : Slots) (t : Flow.Target (Template F Part) Nat) :=
  scheme.invariant.progress ⟨k,r⟩ 0 (t.destination true (values r.val) s)
private theorem fuel (r : Given k) : 1≤scheme.invariant.potential ⟨k,r⟩ := by
  change 1 ≤ if r.val.begin_ then r.val.x.end_-r.val.x.first+2 else r.val.x.end_-r.val.i+1
  split <;>omega

private theorem done (r : Given k) (s) (ok : r.val.x.valid)
    (answer : r.val.x.answer.toUInt64=eval r.val v) : ends r s (stop v) := by
  refine ⟨?_,fuel r⟩
  have out : (values r.val).slots (row (num v))=r.val.x.args (word (eval r.val v)) := by
    have num_ (w : F) : (values r.val).value (num w)=word (eval r.val w) := number r.val r.val.saved w
    simp only [row,Env.slots,List.map_toArray,List.map_cons,List.map_nil,num_];rfl
  change Flow.End.mk r.val.x.spec.ok r.val.x.spec.out _=Flow.End.mk true ((values r.val).slots _) _
  rw [out,Input.spec,if_pos ok,decide_eq_true ok,answer];rfl

private theorem entry (r : Given k) (s) (init : r.val.begin_) :
    ends r s (target (.enter (decide r.val.x.valid))) := by
  by_cases ok : r.val.x.valid
  · rw [decide_eq_true ok]
    let c := start r.val s ok
    refine ⟨node c,rfl,rfl,?_,?_⟩
    · change scheme.invariant.state (node c)=(mid _ _).eval ((values r.val).withSaved s)
      rw [progress c rfl,renderAt,render,shifted,beginAt];rfl
    · change 1+(r.val.x.end_-r.val.x.first+1) ≤ if r.val.begin_ then r.val.x.end_-r.val.x.first+2 else _
      rw [if_pos init];omega
  · rw [decide_eq_false ok]
    refine ⟨?_,fuel r⟩
    change Flow.End.mk r.val.x.spec.ok r.val.x.spec.out _=_
    rw [Input.spec,if_neg ok,decide_eq_false ok];rfl

private theorem continue_ (r : Given k) (s) (go : r.val.begin_=false) (nz : 0<n)
    (le : r.val.i+n≤r.val.x.end_) (seen : r.val.x.plain (8*(r.val.i+n))) :
    ends r s (.more (mid (step n) all)) := by
  let c := advanceTo r.val s (r.val.go go).1 n le seen
  refine ⟨node c,rfl,rfl,?_,?_⟩
  · change scheme.invariant.state (node c)=(mid _ _).eval ((values r.val).withSaved s)
    have full : c.x.skip c.i=0 := by
      change r.val.x.skip (r.val.i+n)=0
      rw [Input.skip,if_neg (by have:=r.val.before;omega)]
    rw [progress c rfl,renderAt,render,advance,full];rfl
  · change 1+(r.val.x.end_-(r.val.i+n)+1) ≤ if r.val.begin_ then _ else r.val.x.end_-r.val.i+1
    simp [go];omega

private theorem next (r : Given k) (s) (go : r.val.begin_=false) (lt : r.val.i<r.val.x.end_) (wide) :
    ends r s (target (cell r.val wide)) := by
  let c := r.val
  have ok := (c.go go).1
  unfold cell
  by_cases clean : c.x.bits c.i=0
  · rw [if_pos clean];exact continue_ r s go (by decide) lt (c.x.one c.seen clean)
  rw [if_neg clean]
  have ans := c.x.stopped ok c.before c.seen clean
  by_cases clamp : c.x.hi<c.x.candidate c.i
  · rw [decide_eq_true clamp]
    apply done r s ok
    rw [ans,Nat.min_eq_left (Nat.le_of_lt clamp)]
    exact UInt64.ofNat_toNat
  · rw [decide_eq_false clamp]
    apply done r s ok
    rw [ans,Nat.min_eq_right (Nat.le_of_not_gt clamp)]
    exact (position c).symm

theorem sound : scheme.soundFor true := by
  intro k r s
  change ends r s (target k.out)
  rw [pick r,route]
  let c := r.val
  by_cases init : c.begin_
  · rw [if_pos init];exact entry r s init
  rw [if_neg init]
  have go : c.begin_=false := by cases h : c.begin_ <;>simp_all
  by_cases lt : c.i<c.x.end_
  · rw [if_pos lt]
    by_cases wide : c.i+4≤c.x.end_
    · rw [if_pos wide]
      by_cases low : c.x.bundle c.i=0
      · rw [if_pos low];exact continue_ r s go (by decide) wide (c.x.group c.seen low)
      · rw [if_neg low];exact next r s go lt true
    · rw [if_neg wide];exact next r s go lt false
  rw [if_neg lt]
  obtain ⟨ok,le⟩ := c.go go
  have seen : c.x.plain (8*c.x.end_) := by rw [show c.x.end_=c.i by omega];exact c.seen
  apply done r s ok
  rw [c.x.finish ok seen];exact UInt64.ofNat_toNat
end Vive.Core.Reference.Library.PackedKey.Ascii
