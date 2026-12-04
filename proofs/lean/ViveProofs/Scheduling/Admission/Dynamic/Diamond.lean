-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Isolation
import ViveProofs.Scheduling.Admission.Dynamic.Paths

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open ViveProofs.Concurrency
open Interference (Move Clean leaves supports)
open Confluence (job thread)
open Vive.Compiler.Correspondence.Scheduling (phase turn forms Branch)
variable {s z : World × σ} {bits : Bits}
open Interference (Chain Independent Diamond Normal)

namespace Session

def Reached (e : Session σ) (x : Data) := ∃ t s bits, e.Seen t s ∧ data t s bits = x
def edge (e : Session σ) (x y : Data) := e.Reached x ∧ ∃ i, e.advance i x y

variable {e : Session σ}

theorem Model.extend (ok : e.Model) (seen_ : e.Reached x) (move_ : e.advance i x y) : e.Reached y := by
  obtain ⟨_,_,_,before,rfl⟩ := seen_
  obtain ⟨_,_,one,same_,_⟩ := ok.actual before move_
  exact ⟨_,_,_,before.after one,same_⟩

theorem Model.clean (ok : e.Model) (seen_ : e.Reached x) : Clean x.1 := by
  obtain ⟨_,_,_,before,rfl⟩ := seen_
  exact (ok.safe before).1

theorem Stable.rule (ok : e.Stable) (seen_ : e.Reached x) : Independent (action e.graph e.cfg e.policy) x.2 x.1 := by
  obtain ⟨_,_,_,before,rfl⟩ := seen_
  exact ok.independent before

theorem Stable.diamond (ok : e.Stable) : Diamond e.edge := by
  rintro _ _ _ ⟨loc,i,left⟩ ⟨_,j,right⟩
  have a := ok.toModel.extend loc left
  have b := ok.toModel.extend loc right
  rcases Move.diamond left right (ok.rule loc) (ok.toModel.clean a) (ok.toModel.clean b) with ⟨fst,snd⟩ | ⟨w,t,l,r⟩
  · exact .inl (Prod.ext fst snd)
  · exact .inr ⟨(t,w),⟨a,j,l⟩,b,i,r⟩

theorem Model.history (ok : e.Model) (path_ : e.path bits ticks u z rest) :
    ∃ n ≤ ticks.length, (phase u = .live → n = ticks.length) ∧
      Chain e.edge (e.origin bits) n (data u z rest) ∧ z.2 = e.host :=
  ok.walk (P := fun _ => True) (fun _ seen_ step => ⟨⟨_,_,_,seen_,rfl⟩,_,step⟩) path_ (fun _ _ => trivial) e.initial_seen

theorem final : Normal e.edge (Serial.final out x) := by
  rintro _ ⟨_,_,move_⟩
  have bad := Move.live move_
  cases out <;> contradiction

end Session

end ViveProofs.Scheduling.Admission.Dynamic
