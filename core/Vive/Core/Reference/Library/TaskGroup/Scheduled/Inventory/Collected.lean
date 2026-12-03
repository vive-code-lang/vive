-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory.Timeline

/-! Initialize the inventory with the vacant result arena.
    A completed dispatcher leaves only stopped lanes,
    so every issued job has a result at its own index. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory

open Claim (Request Cells)
open Dialogue (Method)
open SharedCell (full)
open Provider.Shared (Cell install)
variable {f : Method p dst} {u : Scope} {start : Request}
variable {cs ds need give : Ledger} {s : Scene} {raised : Bool} {v : Value}
variable {r : Request} {m : Memory} {h k : Store}

def initial (r : Request) (flag : Bool) : Scene := ⟨r.jobs,Array.replicate r.jobs.size .vacant,flag⟩

def Fresh (r : Request) := r.memory.arenas[r.pool]? = some (Array.replicate r.jobs.size .vacant)

theorem entered (fresh : Fresh start) (ready : u.ready load start.original raised host) :
    Coupled f u start raised (initial start raised) [] start.memory (load host) := by
  refine ⟨⟨by simp [initial],fun flag => ⟨flag,rfl⟩,.inl rfl,?_,by simp,fun flag => .inl flag⟩,
    ⟨rfl,fun _ _ => rfl⟩,fresh,ready⟩
  intro i
  by_cases bound : i < start.jobs.size
  · simp [initial,bound,jobsAt]; exact .vacant
  · simp [initial,bound,jobsAt,Array.getElem?_eq_none (Nat.le_of_not_gt bound)]; exact .outside

theorem Position.width (pos : Position f policy flag live job credits stage) : stage.isSome = job.isSome := by
  cases pos <;> rfl

theorem Sound.width (sound : Sound f start raised s cs) : s.cells.size = start.jobs.size := by
  have eq (i : Nat) := (sound.position i).width
  have forward := eq s.cells.size
  have reverse := eq start.jobs.size
  simp at forward reverse
  omega

private theorem tagged (h : Lane.outcome false v = Lane.outcome ok val) : ok = false := by
  cases ok <;> simp_all [Lane.outcome]

private theorem canceled (pos : Position f policy flag fresh job tickets (some (.filled (Lane.outcome false v)))) :
    flag = true := by
  generalize eq : some (Destination.Cell.filled _) = value_ at pos
  cases pos <;> first | contradiction | cases Option.some.inj eq | skip
  rename_i cond
  exact cond (tagged (Destination.Cell.filled.inj (Option.some.inj eq)))

private theorem result (pos : Position f policy flag false (some job) [] cell) :
    ∃ ok val, cell = some (.filled (Lane.outcome ok val)) ∧ Computed f policy job ok val := by
  cases pos with | ready task _ => exact ⟨_,_,rfl,task⟩

structure Collected (f : Method p dst) (r : Request) (input : Bool) (s : Scene) : Prop where
  width : s.cells.size = r.jobs.size
  unstarted : s.jobs = r.jobs.extract 0 s.jobs.size
  complete : s.flag = false → s.jobs.size = 0
  cancelled : input = true → s.jobs = r.jobs
  status : s.flag = true ↔ input = true ∨ Failed s.cells
  vacant : ∀ (i : Nat), i < s.jobs.size → s.cells[i]? = some .vacant
  delivered : ∀ (i : Nat) job, s.jobs.size ≤ i → r.jobs[i]? = some job →
    ∃ ok val, s.cells[i]? = some (.filled (Lane.outcome ok val)) ∧ Computed f r.policy job ok val

theorem Sound.collected (sound : Sound f start raised s (resting n)) (has : 0 < n) : Collected f start raised s := by
  have stopped := sound.evidence .stopped (by simp [resting,show n ≠ 0 by omega])
  refine ⟨sound.width,sound.unstarted,fun low => stopped.resolve_right (by simp [low]),
    fun yes => (sound.fixed yes).2,?_,fun _ hi => (sound.reachable hi).2,?_⟩
  · constructor
    · simpa [resting,marked] using sound.cause
    · rintro (up|⟨i,v,failed⟩)
      · exact (sound.fixed up).1
      · exact canceled (failed ▸ sound.position i)
  · intro i job hi value_
    have pos := sound.position i
    simp [jobsAt,resting,pending,show ¬i < s.jobs.size by omega,value_] at pos
    exact result pos

private theorem idle (p : Credit → Bool) (no : p .stopped = false) : List.countP p (resting n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [resting,List.replicate_succ,no]

theorem ready (state : Coupled f u start raised s (resting n) m (load host)) : u.ready load (payload start s) s.flag host := by
  have counts : scope u (resting n) = u := by simp [scope,idle shared rfl,idle cloned rfl]
  have empty : held (resting n) = [] := by simp [held,resting,guard]
  simpa [Scope.ready,project,counts,empty,bank] using state.state

@[simp] theorem permit_resting : permit (resting n) = false := by simp [permit,resting,checked]

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory
