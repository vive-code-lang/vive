-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Starts.Frames

namespace Vive.Core.Reference.Library.PackedKey.Starts
open Adapter
private def ends (r : Given k) (s : Slots) (t : Flow.Target (Template F Part) Nat) :=
  scheme.invariant.progress ⟨k,r⟩ 0 (t.destination true (values r.val) s)

private theorem done (r : Given k) (s) (v : Bool)
    (answer : r.val.x.reply=if v then 1 else 0) : ends r s (stop v) := by
  constructor
  · change Flow.End.mk true (r.val.x.args (word r.val.x.reply)) r.val.x.mem=_
    rw [answer];rfl
  · change 1 ≤ if r.val.begin_ then r.val.x.count+2 else r.val.x.count-r.val.i+1
    split <;> omega

private theorem entry (r : Given k) (s) (init : r.val.begin_) (ok : r.val.x.fits) :
    ends r s (.more (mid 0)) := by
  let c := start r.val s ok
  refine ⟨node c,rfl,rfl,?_,?_⟩
  · change scheme.invariant.state (node c)=(mid 0).eval ((values r.val).withSaved s)
    rw [progress c rfl,renderAt,render];rfl
  · change 1+(r.val.x.count-0+1) ≤ if r.val.begin_ then r.val.x.count+2 else _
    rw [if_pos init];omega

private theorem compare (r : Given k) (s) (go : r.val.begin_=false) (lt : r.val.i<r.val.x.count)
    (same : r.val.x.a r.val.i=r.val.x.b r.val.i) : ends r s (.more (mid (i+1))) := by
  let c := advanceTo r.val s (r.val.ok go) lt same
  refine ⟨node c,rfl,rfl,?_,?_⟩
  · have inc : eval r.val (i+1)=(r.val.i+1).toUInt64 := (UInt64.ofNat_add ..).symm
    change scheme.invariant.state (node c)=(mid (i+1)).eval ((values r.val).withSaved s)
    rw [progress c rfl,renderAt,render,inc];rfl
  · change 1+(r.val.x.count-(r.val.i+1)+1) ≤ if r.val.begin_ then _ else r.val.x.count-r.val.i+1
    simp [go];omega

theorem sound : scheme.soundFor true := by
  intro k r s
  change ends r s (target k.out)
  rw [pick r,route]
  let c := r.val
  by_cases first_ : c.begin_
  · rw [if_pos first_]
    by_cases fits : c.x.fits
    · rw [decide_eq_true fits];exact entry r s first_ fits
    · rw [decide_eq_false fits]
      apply done r s false
      have no : ¬c.x.found := fun yes => fits (c.x.holds.mp yes).1
      exact if_neg no
  rw [if_neg first_]
  have go : c.begin_=false := by cases h : c.begin_ <;>simp_all
  by_cases lt : c.i<c.x.count
  · rw [if_pos lt]
    by_cases eq : c.x.a c.i=c.x.b c.i
    · rw [eq,beq_self_eq_true];exact compare r s go lt eq
    · rw [beq_eq_false_iff_ne.mpr eq];exact done r s false (c.x.fail lt c.seen eq)
  rw [if_neg lt]
  have last : c.i=c.x.count := by have:=c.bound;omega
  have tail := c.x.tail (c.ok go) (by rw [←last];exact c.seen)
  by_cases empty : c.x.rem=0
  · rw [if_pos empty]
    exact done r s true (if_pos (tail.mpr (.inl empty)))
  · rw [if_neg empty]
    have flag : c.x.found=(cut (c.x.a c.i) (c.x.b c.i) c.x.rem==0) := by
      apply Bool.eq_iff_iff.mpr
      rw [tail,beq_iff_eq,last];simp [empty]
    exact done r s _ (congrArg (fun b : Bool => if b then (1 : UInt64) else 0) flag)
end Vive.Core.Reference.Library.PackedKey.Starts
