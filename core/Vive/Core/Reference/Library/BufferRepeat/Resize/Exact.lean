-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Resize.Grow

/-! Exact resizing selects either truncation or exact growth.
    The checked caller restores the seed on both exits. -/
namespace Vive.Core.Reference.Library.BufferRepeat.Resize
open Machine
open Library.Compaction

def exactCode (trim grow : String) : List Instr :=
  [.step (.len 3 0) 1 1,.step (.cmp .lt (.reg 1) (.reg 3)) 2 4,
   .step (.call trim [] [0,1] []) 3 6,.jump 5,.step (.call grow [] [0,1,2] []) 5 6,.ret true,.ret false]

structure Exact (p : Checked) (q : CheckedProc) (w : Bool) where
  trim : Library.Worker p (fun q => PLift (Truncate.Certificate q))
  longer : Library.Worker p (fun q => Grows p q w)
  body : Body q (exactCode trim.name longer.name) 1

def Exact.read? [DecidableEq Instr] (w : Bool) (p : Checked) (q : CheckedProc) : Option (Exact p q w) := do
  let trim ← Library.Worker.find? p q 2 Truncate.read?
  let longer ← Library.Worker.find? p q 4 (Grows.read? w p)
  let body ← body? q (exactCode trim.name longer.name) 1
  return ⟨trim,longer,body.down⟩

def measured (r : Request w) (slots : Slots) := slots.push (word r.live.size.toUInt64)

private theorem Exact.start (c : Exact p q w) (r : Request w) :
    run p r.policy q r.mem (fuel+2) 0 (entrySlots q (input r)) =
      run p r.policy q r.mem fuel (if r.stop.toNat < r.live.size then 2 else 4) (measured r (input r)) := by
  let first := (input r).push none
  let next := measured r (input r)
  have measured_ : runOp r.policy first r.mem (.len 3 0) = .ok ⟨true,next,r.mem⟩ := rfl
  have fit : r.live.size < 2^64 := Nat.lt_of_le_of_lt r.valid r.fit
  have cmp : runOp r.policy next r.mem (.cmp .lt (.reg 1) (.reg 3)) =
      .ok ⟨decide (r.stop.toNat < r.live.size),next,r.mem⟩ := by
    rw [show decide (r.stop.toNat < r.live.size) = decide (r.stop < r.live.size.toUInt64) by
      simp [UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' fit]]; rfl
  rw [entry_vacant_locals c.body.vacant]
  change run p r.policy q r.mem (fuel+2) 0 first = _
  rw [step (c.body.site 0) measured_,if_pos rfl,step (c.body.site 1) cmp]
  simp [next]

private theorem Exact.shrinks (c : Exact p q w) (r : Request w) (small : r.stop.toNat < r.live.size) :
    (resize true r).runs p q (12+5*(resize true r).units) := by
  rw [resize,if_pos small]
  simp only [Adapter.Call.runs,List.length_drop,Array.length_toList]
  let start := measured r (input r)
  let out := args r r.cap (Truncate.kept r.live r.stop)
  let after := Truncate.discard r.mem (r.live.toList.drop r.stop.toNat)
  have cut := Truncate.Certificate.truncate (p:=p) (policy:=r.policy) (m:=r.mem) c.trim.cert.down r.cap r.live r.stop
  have pass : ([0,1].map fun i => start[i]!).toArray = Truncate.args r.cap r.live r.stop := rfl
  have tail : Returns p r.policy 2 ⟨q,3,measured r out⟩ after true out after :=
    ⟨_,(jump (c.body.site 3)).trans (ret (c.body.site 5)),rfl⟩
  have site : q.code[2]?=some (.step (.call c.trim.name [] [0,1] []) 3 6) := c.body.site 2
  have done := c.trim.call site pass cut (by change 2 ≤ 2; decide) rfl tail
  have pre := c.start (fuel:=3*(r.live.size-r.stop.toNat)+4+1+2) r
  rw [if_pos small] at pre
  exact (done.before pre).extend (by omega)

private theorem Exact.extends (c : Exact p q w) (r : Request w) (large : ¬ r.stop.toNat < r.live.size) :
    (resize true r).runs p q (12+5*(resize true r).units) := by
  rw [resize,if_neg large]
  let start := measured r (input r)
  let res := grow true r
  have run_ := c.longer.cert.executes r
  have pass : ([0,1,2].map fun i => start[i]!).toArray = res.args := rfl
  have tail : Returns p r.policy 1 ⟨q,if res.ok then 5 else 6,measured r res.out⟩
      res.final res.ok res.out res.final := by
    cases res.ok
    · exact ⟨_,ret (c.body.site 6),rfl⟩
    · exact ⟨_,ret (c.body.site 5),rfl⟩
  have site : q.code[4]?=some (.step (.call c.longer.name [] [0,1,2] []) 5 6) := c.body.site 4
  have done := c.longer.call site pass run_ (by change 3 ≤ 3; decide) rfl tail
  have pre := c.start (fuel:=8+5*res.units+1+1) r
  rw [if_neg large] at pre
  exact (done.before pre).extend (by unfold res; omega)

def exact? [DecidableEq Instr] (w : Bool) (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation (resize (w:=w) true) p q) := do
  let c ← Exact.read? w p q
  return ⟨⟨12,5⟩,fun r => by
    by_cases h : r.stop.toNat < r.live.size
    · exact c.shrinks r h
    · exact c.extends r h⟩

end Vive.Core.Reference.Library.BufferRepeat.Resize
