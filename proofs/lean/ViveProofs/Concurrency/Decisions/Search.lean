-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Decisions.Choices
import Vive.Core.Reference.FrameOccupancy.Arena.Certificate
import Vive.Core.Reference.Interleaving.Execute

/-! Symbolic search of the actual scheduler. The depth determines
    the bound established by a successful search. Shorter prefixes
    can return early, in which case the terminal condition also holds. -/
namespace ViveProofs.Concurrency.Decisions
open Vive.Core Reference

open Scheduler (Task World)
open Interleaving.Schedule (run)
open Vive.Runtime.Service (RunOptions)

abbrev Post := RunPolicy → Machine.Stop → Memory → Prop
abbrev Witness (post : Post) := ∀ (h : History) (stop : Machine.Stop) (m : Memory), Result (PLift (Valid h (fun p => post p stop m)))

def meets (P : Prop) (post : Post) (policy : RunPolicy) (t : Task) (w : World) :=
  match t with
  | .returned s .. => post policy s w.memory
  | _ => P

def Reaches (graph : Checked) (cfg : RunOptions) (n : Nat) (post : Post) (t : Task) (w : World) (p : RunPolicy) :=
  ∀ ticks, ∃ u z, run graph cfg p t w ticks = .ok (u,z) ∧ meets (ticks.length < n) post p u z

theorem Reaches.finish {ticks : List Nat} (found : Reaches graph cfg n post t w p) (len : n ≤ ticks.length) :
    ∃ s hs bs z, run graph cfg p t w ticks = .ok (.returned s hs bs,z) ∧ post p s z.memory := by
  obtain ⟨u,z,ran,test⟩ := found ticks
  cases u <;> simp only [meets] at test <;> try omega
  exact ⟨_,_,_,z,ran,test⟩

theorem Reaches.terminal (found : Reaches graph cfg n post t w p) (ran : run graph cfg p t w ticks = .ok (.returned s hs bs,z)) :
    post p s z.memory := by
  obtain ⟨_,_,one,valid⟩ := found ticks
  cases ran.symm.trans one
  exact valid

private theorem done (test : post p stop w.memory) : Reaches graph cfg n post (.returned stop hs bs) w p :=
  fun _ => ⟨_,_,Interleaving.Schedule.idle,test⟩

private def Rest (graph : Checked) (cfg : RunOptions) (n : Nat) (post : Post) (k : Choice (Result (Task × World))) (p : RunPolicy) :=
  ∃ u z, k.take p = .ok (u,z) ∧ Reaches graph cfg n post u z p

private theorem step (init : meets True post p t w) (more : ∀ k ∈ choices graph cfg t w, Rest graph cfg n post k p) :
    Reaches graph cfg (n+1) post t w p := by
  intro ticks
  cases ticks with
  | nil => exact ⟨_,_,rfl,by simpa using init⟩
  | cons i rest =>
    obtain ⟨k,included,hit⟩ := covers graph cfg t w i
    obtain ⟨u,z,move,follow⟩ := more k included
    obtain ⟨last,v,ran,test⟩ := follow rest
    refine ⟨last,v,?_,by simpa using test⟩
    rw [run,hit,move]
    exact ran

/-- Enumerate selectable transitions and their policy answers. A
    terminal condition need only hold for policies on its own path. -/
def search (graph : Checked) (cfg : RunOptions) (accept : Witness post) (n : Nat) (t : Task) (w : World) (h : History) :
    Result (PLift (Valid h (Reaches graph cfg n post t w))) :=
  match t with
  | .returned stop .. => do
    let test ← accept h stop w.memory
    return ⟨fun _ valid => done (test.down _ valid)⟩
  | other@(.active _) | other@(.joining ..) => do
    match n with
    | 0 => throw "worker path exceeds the supplied depth"
    | fuel+1 =>
      let more ← Ownership.Arena.each (P := fun k => Valid h (Rest graph cfg fuel post k))
        (fun k => branch h k.query fun sample hist same =>
          match ran : k.take sample with
          | .error why => .error why
          | .ok (u,z) => do
            let rest ← search graph cfg accept fuel u z hist
            return ⟨fun p path => ⟨_,_,(k.agrees (same p path)).trans ran,rest.down p path⟩⟩) (choices graph cfg other w)
      return ⟨by subst_vars; exact fun p valid => step (by trivial) (fun k member => more.down k member p valid)⟩

end ViveProofs.Concurrency.Decisions
