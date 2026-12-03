-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Packing

/-! The indexed public result of a hosted task group.
    Its vacant prefix is precisely the returned queue.
    Each occupied slot carries the unique standalone
    result of the callback on the corresponding input. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Public

open Interleaving.CallTree (Chain Selection serial select? projectedOracle)
open Interleaving.Hosted (Driver)
open Dialogue (Method)
open Inventory (Scene)
variable {d : Driver σ} {load : σ → Store} {l : Group.Linked source p q}
  {f : Method p dst} {r t : Claim.Request}

open Group (Input returned)
open Lane (Event)
variable {x : Input}

structure Partition (f : Method p dst) (x : Input) (initial : Bool) (xs : List Event) (final_ : Bool) : Prop where
  size : xs.length ≤ x.jobs.size
  each : ∀ (i : Nat) e, xs[i]? = some e →
    e.index+i+1 = x.jobs.size ∧ x.jobs[e.index]? = some e.job ∧ Computed f x.policy e.job e.ok e.result
  all : final_ = false → xs.length = x.jobs.size
  idle : initial = true → xs = []
  status : final_ = true ↔ initial = true ∨ ∃ e ∈ xs, e.ok = false

private theorem direct (skip_ : flag = true ∨ x.jobs.size = 0) : Partition f x flag [] flag := by
  refine ⟨by simp,by simp,?_,fun _ => rfl,by simp⟩
  intro clear
  exact (skip_.resolve_left (by simp [clear])).symm

theorem Indexed.partition (h : Indexed f x.prepared s xs) (packed : Inventory.Collected f x.prepared flag s) :
    Partition f x flag xs s.flag := by
  have total : s.jobs.size + xs.length = x.jobs.size := h.size
  refine ⟨by omega,fun i e ht => ?_,fun low => ?_,fun up => ?_,h.status packed⟩
  · have at_ := h.each i e ht
    exact ⟨at_.index,at_.job,at_.task⟩
  · rw [packed.complete low,Nat.zero_add] at total
    exact total
  · have size_ : s.jobs.size = x.jobs.size := congrArg Array.size (packed.cancelled up)
    exact List.eq_nil_of_length_eq_zero (by omega)

theorem Written.published (info : Written f n x.prepared initial_ log t d_) :
    ∃ xs, Partition f x initial_ xs d_ ∧ x.finish t.original (some (Group.published t)) = returned x xs := by
  obtain ⟨u,host,scene,team_,state,pool,cap,_,jobs,rfl⟩ := info
  obtain ⟨xs,h⟩ := indexed state.toCollected
  have total : scene.jobs.size + xs.length = x.jobs.size := h.size
  have res : Group.results t = Group.suffix scene.jobs.size xs := by
    simp only [Group.results,Claim.Request.arena,pool,Std.HashMap.getElem!_eq_get!_getElem?,state.settled]
    exact h.packing state.toCollected
  have old : t.original = Value.buffer x.capacity (x.jobs.extract 0 scene.jobs.size) := by
    unfold Claim.Request.original
    rw [jobs,cap]
    exact congrArg (Value.buffer _) state.unstarted
  refine ⟨xs,h.partition state.toCollected,?_⟩
  rw [Group.returned,show x.jobs.size-xs.length = scene.jobs.size by omega,old,Group.published,res,Group.suffix_count]

def Complete (f : Method p dst) (x : Input) (base : Store) (clones : Nat) (initial : Bool) (slots : Slots) (after : Store) :=
  ∃ xs flag, Partition f x initial xs flag ∧ slots = Group.returned x xs ∧ after = Group.signaled x base clones flag

theorem Report.success (init : Group.live x base clones flag) (h : Report l x base clones flag (.returned true slots) m after) :
    Complete l.dispatch.lane.method x base clones flag slots after := by
  generalize eq : Machine.Stop.returned true slots = stop at h
  cases h with
  | direct enabled_ skip_ =>
    obtain ⟨tag,rfl⟩ := Machine.Stop.returned.inj eq
    refine ⟨[],flag,direct skip_,?_,init.kept.symm⟩
    simp [Group.returned,Input.short,←tag,Input.bare,Input.buffer,Group.suffix]
  | complete _ _ _ work _ =>
    obtain ⟨_,rfl⟩ := Machine.Stop.returned.inj eq
    obtain ⟨xs,partition,output⟩ := Written.published work
    exact ⟨xs,_,partition,output,rfl⟩
  | disabled _ | decline _ | denied _ _ _ => cases eq

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Public
