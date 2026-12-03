-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Result
import Vive.Core.Reference.Library.TaskGroup.Group.Restored

/-! A successful scheduled group retains the capacity for
    its result array and closes the private arena. Its
    other storage and all handle counts are restored. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Public

open Interleaving.CallTree (Chain Selection serial select? projectedOracle)
open Interleaving.Hosted (Driver)
open Dialogue (Method)
open Inventory (Scene)
variable {d : Driver σ} {load : σ → Store} {l : Group.Linked source p q}
  {f : Method p dst} {r t : Claim.Request}

open Group (Input)
variable {x : Input}

theorem Report.arenas (h : Report l x base clones flag stop mem after) (fresh : x.memory.arenas[x.pool]? = none) :
    ∀ i : Nat, mem.arenas[i]? = x.memory.arenas[i]? := by
  intro i
  apply Group.Report.arenas _ h fresh
  rintro _ _ _ ⟨_,_,_,_,state,eq,_⟩
  exact ⟨eq,state.others i⟩

def charged (x : Input) (flag : Bool) :=
  let attempts := if x.jobs.size = 0 then 0 else if flag then 1 else 2
  let arena := if x.jobs.size = 0 ∨ flag then 0 else 1
  {x.memory with
    held := x.memory.held + x.jobs.size
    attempts := x.memory.attempts + attempts
    nextArena := x.memory.nextArena + arena}

private theorem request (n : Nat) (ok : (Reference.request policy mem n).1) (pos : n ≠ 0) :
    (Reference.request policy mem n).2 = {mem with attempts := mem.attempts+1, held := mem.held+n} := by
  unfold Reference.request at *
  simp only [beq_iff_eq,if_neg pos] at ok ⊢
  rw [if_pos ok]

private theorem short (ok : x.direct.1) (why : flag = true ∨ x.jobs.size = 0) : x.direct.2 = charged x flag := by
  by_cases pos : x.jobs.size = 0
  · simp [charged,Input.direct,Reference.request,pos]
  · have up := why.resolve_right pos
    simp [charged,pos,up,Input.direct,request _ ok pos]

private theorem after_ (yes : x.allocate.1) (run_ : x.active flag) :
    {SharedCell.dispose x.pending with arenas := x.memory.arenas} = charged x flag := by
  obtain ⟨_,rfl,pos⟩ := run_
  have calc_ : x.allocate.2 = {x.provided with attempts := x.provided.attempts+1, held := x.provided.held+x.jobs.size} := request _ yes pos
  simp only [SharedCell.dispose,Input.pending,x.pool_eq,calc_,Input.provided,
    SharedCell.Creation.charged,charged,if_neg pos,↓reduceIte]
  simp [pos]; omega

theorem Report.storage (h : Report l x base clones flag (.returned true slots) mem after) :
    {mem with arenas := x.memory.arenas} = charged x flag := by
  generalize eq : Machine.Stop.returned true slots = stop at h
  cases h with
  | direct _ stop_ =>
    have yes := (Machine.Stop.returned.inj eq).1.symm
    rw [short yes stop_]; rfl
  | complete enabled_ _ ok saw _ =>
    obtain ⟨u,b,s,_,state,_⟩ := saw
    have saved := congrArg (fun m => {SharedCell.dispose m with arenas := x.memory.arenas}) state.frame
    exact saved.trans (after_ ok enabled_)
  | disabled _ | decline _ | denied _ _ _ => cases eq

theorem Report.projection (h : Report l x base clones flag (Dialogue.visible 4 (.returned ok slots)) mem after) :
    ∃ out, Prefix out slots ∧ Report l x base clones flag (.returned ok out) mem after := by
  obtain ⟨b,out,eq⟩ := Group.Report.returned h
  rw [eq] at h
  rw [←Group.Report.size h] at eq
  obtain ⟨rfl,seen⟩ := visible_prefix eq
  exact ⟨out,seen,h⟩

theorem Plan.called {l : Group.Linked src p q} (s : Plan l) (ports : Service l x d load) (live : Group.live x base clones flag)
    (actual : Interleaving.CallTree.Returned d load p x.policy q x.args x.memory base out after) :
    ∃ vals, Prefix vals out.slots ∧ Report l x base clones flag (.returned out.ok vals) out.mem after :=
  (s.result ports live actual).projection

theorem Plan.output (s : Plan l) (ports : Service l x d load) (old : Group.live x (load before) clones flag)
    {a : Scheduler.Activation} {w : Scheduler.World} (outer : a.stack = [])
    (initialFrame : a.frame = Machine.frame q x.args) (memory : w.memory = x.memory)
    (run_ : Interleaving.Hosted.run d p cfg x.policy (.active a) (w,before) fuel admit =
      .ok (.returned (.returned ok slots) grants banks,v,after)) :
    ∃ out, Prefix out slots ∧ Report l x (load before) clones flag (.returned ok out) v.memory (load after) :=
  (s.executed ports old outer initialFrame memory run_).projection

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Public
