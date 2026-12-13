-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.Resize.Copy
import Vive.Core.Reference.Library.BufferRepeat.Resize.Exact

/-! Compose the ordinary reserve, fill and truncate bounds. A
    denied allocation returns the original owner and seed. -/
namespace Vive.Core.Reference.Library.BufferRepeat.Resize
open Machine
open Library.Compaction

def Copies.fixed (c : Copies p q w) := c.reserve.cert.cost.fixed + 12
abbrev Copies.Executes (c : Copies p q w) (r : Request w) :=
  (resize false r).runs p q (c.fixed+5*(resize false r).units)

private theorem Copies.cut (c : Copies p q w) (r : Request w) (small : r.stop.toNat < r.live.size) :
    c.Executes r := by
  rw [Executes,resize,if_pos small]
  simp only [Adapter.Call.runs,List.length_drop,Array.length_toList]
  let start := state r (input r) false
  let out := args r r.cap (Truncate.kept r.live r.stop)
  let after := Truncate.discard r.mem (r.live.toList.drop r.stop.toNat)
  have cut := Truncate.Certificate.truncate (p:=p) (policy:=r.policy) (m:=r.mem) c.trim.cert.down r.cap r.live r.stop
  have pass : ([0,1].map fun i => start[i]!).toArray = Truncate.args r.cap r.live r.stop := rfl
  have tail : Returns p r.policy 1 ⟨q,8,state r out false⟩ after true out after :=
    ⟨_,ret (c.body.site 8),rfl⟩
  have site : q.code[7]?=some (.step (.call c.trim.name [] [0,1] []) 8 9) := c.body.site 7
  have done := c.trim.call site pass cut (by change 2 ≤ 2; decide) rfl tail
  have pre := c.start (fuel:=3*(r.live.size-r.stop.toNat)+4+1+1) r
  simp only [pc,show larger r = false by simp [larger];omega,Bool.false_eq_true,small,↓reduceIte] at pre
  exact (done.before pre).extend (by unfold fixed; omega)

private theorem Copies.same (c : Copies p q w) (r : Request w) (eq : r.stop.toNat = r.live.size) :
    c.Executes r := by
  have amount_ : capacity false r = r.cap := if_pos (eq ▸ r.valid)
  have offer : ticket false r = (true,r.mem) := by simp [ticket,amount_,Reference.request]
  have stable : extended r = r.live := by simp [extended,added,eq]
  simp only [Executes,resize,eq,Nat.lt_irrefl,↓reduceIte,grow,offer,amount_,stable,Adapter.Call.runs]
  let ready := state r (input r) false
  have pre := c.start (fuel:=1) r
  simp [pc,larger,eq] at pre
  have done : Returns p r.policy 1 ⟨q,8,ready⟩ r.mem true (input r) r.mem :=
    ⟨_,ret (c.body.site 8),rfl⟩
  exact (done.before pre).extend (by unfold fixed; omega)

private theorem Copies.fills (c : Copies p q w) (r : Request w) (m : Memory) :
    Returns p r.policy (8+5*added r) ⟨q,4,state r (args r (capacity false r) r.live) true⟩ m true
      (args r (capacity false r) (extended r)) m := by
  let cap := capacity false r
  let start := args r cap r.live
  let out := args r cap (extended r)
  obtain ⟨kept,room,fit⟩ := bounds false r
  have filled : Returns p r.policy (5*added r+5) (frame c.fill.proc start) m true out m :=
    Fill.Worker.fills c.fill.cert.down r.seed fit (Nat.le_trans r.valid kept) room
  have tail : Returns p r.policy 2 ⟨q,5,state r out true⟩ m true out m :=
    ⟨_,(jump (c.body.site 5)).trans (ret (c.body.site 8)),rfl⟩
  have site : q.code[4]?=some (.step (.call c.fill.name [] [0,1,2] []) 5 9) := c.body.site 4
  have pass : ([0,1,2].map fun i => (state r start true)[i]!).toArray=start := rfl
  exact (c.fill.call site pass filled (by change 3≤3; decide) rfl tail).extend (by omega)

private theorem Copies.grows (c : Copies p q w) (r : Request w) (big : r.live.size < r.stop.toNat) :
    c.Executes r := by
  rw [Executes,resize,if_neg (Nat.not_lt_of_ge (Nat.le_of_lt big))]
  unfold grow
  generalize award : ticket false r = offer
  obtain ⟨ok,after⟩ := offer
  let cap := if ok then capacity false r else r.cap
  let work := if ok then added r else 0
  let out := args r cap (if ok then extended r else r.live)
  let start := state r (input r) true
  let ready := state r (args r cap r.live) true
  have allocated := reserved c.reserve.cert r (Nat.le_of_lt big) award
  have pass : ([0,4].map fun i => start[i]!).toArray = reserveArgs r r.cap := rfl
  have site : q.code[3]?=some (.step (.call c.reserve.name [] [0,4] []) 4 9) := c.body.site 3
  have tail : Returns p r.policy (8+5*work) ⟨q,if ok then 4 else 9,ready⟩ after ok out after := by
    cases ok
    · exact ⟨ready,ret (c.body.site 9),rfl⟩
    · exact c.fills r after
  have done := c.reserve.call site pass allocated (by change 2≤2; decide) rfl tail
  have pre := c.start (fuel:=c.reserve.cert.cost.fixed+1+(8+5*work)) r
  simp only [pc,show larger r = true by simp [larger,big],↓reduceIte] at pre
  change Returns p r.policy (c.fixed+5*work) (frame q (input r)) r.mem ok out after
  exact (done.before pre).extend (by unfold fixed; omega)

def copy? [DecidableEq Instr] (w : Bool) (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation (resize (w:=w) false) p q) := do
  let c ← Copies.read? w p q
  return ⟨⟨c.fixed,5⟩,fun r => by
    rcases Nat.lt_trichotomy r.stop.toNat r.live.size with small | same | big
    · exact c.cut r small
    · exact c.same r same
    · exact c.grows r big⟩

def resize? [DecidableEq Instr] (w exactGrowth : Bool) (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation (resize (w:=w) exactGrowth) p q) :=
  match exactGrowth with
  | true => exact? w p q
  | false => copy? w p q

end Vive.Core.Reference.Library.BufferRepeat.Resize
