-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Generated.Launch

/-! Each emitted task attempt reports transport success. Its union tag selects the finished or failed arm, and the single active payload cell contains the job’s prescribed word. The displayed values are recovered from the actual scheduled pair before the pthread rejoin. -/
namespace Vive.C.Sync.TaskPair.Generated

open Native (Recipe Keys notes)
open Joined (Side)
open Callback.Workers (Term)
open Callback.Workers (Program Mode Return concrete)
open Native (TestHead LiveHead TestPair LivePair Branch Cursor Run Descriptor Holds)
open Atomic (Heap)
variable {p : Program} {x : Keys} {h : Heap}

def jobs (c : Config) (n key : UInt64) : LivePair :=
  let t := zero n
  let ret := fun v => Native.Head.ret ⟨.success,[.word n,.word key,.word (if t then 1 else 0),.word v]⟩
  ⟨ret n,ret (if t then c.error else c.success)⟩

theorem reports (x : Keys) : (pair (result c (zero x.count))).map x = jobs c x.count x.token := by
  unfold result jobs
  cases z : zero x.count
  · rfl
  · have eq : x.count = 0 := of_decide_eq_true z
    rw [eq]; rfl

theorem PlanAt.jobs (pl : PlanAt p sym c (zero x.count)) (lib : Atomic.Checked text) (fit : Holds p n)
    (covered : (phase x).need.Sublist ss) :
    Native.schedule p n text (pl.team.map x) (scene h x (phase x)) ss =
      some ⟨Generated.jobs c x.count x.token,notes x ((phase x).log ss),scene h x ((phase x).after_ ss)⟩ := by
  obtain ⟨u,mem,ph,run⟩ := rounds (x := x) (h := h) lib fit pl.closure.transitions pl.closure.first_ ss
  change u.phase = (phase x).after_ ss at ph
  have end_ : u.phase.finished := ph.symm ▸ Phase.completed.mpr covered
  change Native.schedule p n text (pl.team.map x) (scene h x (phase x)) ss =
    some ⟨(pair u.team).map x,notes x ((phase x).log ss),scene h x u.phase⟩ at run
  rw [Reader.Closed.final_ pl.closure.transitions mem end_,reports,ph] at run
  exact run

end Vive.C.Sync.TaskPair.Generated
