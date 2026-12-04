-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Tracks
import ViveProofs.Concurrency.Interference.Reduction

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
variable {e : Session σ} {v : Projection σ κ ρ} {op : Projection.Operation κ}

def Within (e : Session σ) (v : Projection σ κ ρ) (x : Projection.Value κ) :=
  ∃ t s bits, e.Seen t s ∧ v.data t s bits = x

def reduction (e : Session σ) (v : Projection σ κ ρ) (op : Projection.Operation κ) (x y : Projection.Value κ) :=
  e.Within v x ∧ ∃ i, Projection.follows op i x y

theorem Tracks.extend (ok : e.Tracks v op) (seen_ : e.Within v x) (move_ : Projection.follows op i x y) : e.Within v y := by
  obtain ⟨_,_,_,before,rfl⟩ := seen_
  obtain ⟨_,_,one,same_,_⟩ := ok.actual before move_
  exact ⟨_,_,_,before.after one,same_⟩

structure Consistent (e : Session σ) (v : Projection σ κ ρ) (op : Projection.Operation κ) : Prop extends e.Tracks v op where
  clean : ∀ {x}, e.Within v x → Clean x.1
  independent : ∀ {x}, e.Within v x → Independent op x.2 x.1

theorem Consistent.diamond (ok : e.Consistent v op) : Diamond (e.reduction v op) := by
  rintro _ _ _ ⟨loc,i,left⟩ ⟨_,j,right⟩
  have a := ok.toTracks.extend loc left
  have b := ok.toTracks.extend loc right
  rcases Move.diamond left right (ok.independent loc) (ok.clean a) (ok.clean b) with ⟨fst,snd⟩ | ⟨w,t,l,r⟩
  · exact .inl (Prod.ext fst snd)
  · exact .inr ⟨(t,w),⟨a,j,l⟩,b,i,r⟩

theorem Tracks.history (ok : e.Tracks v op) (path_ : e.path bits ticks u z rest) :
    ∃ n ≤ ticks.length, (phase u = .live → n = ticks.length) ∧
      Chain (e.reduction v op) (v.data e.start e.initial bits) n (v.data u z rest) ∧ v.retained z.2 = v.retained e.host :=
  ok.walk (P := fun _ => True) (fun _ seen_ step => ⟨⟨_,_,_,seen_,rfl⟩,_,step⟩) path_ (fun _ _ => trivial) e.initial_seen

theorem completed : Normal (e.reduction v op) (Serial.final out x) := by
  rintro _ ⟨_,_,move_⟩
  have bad := Move.live move_
  cases out <;> contradiction

theorem stopped (stop_ : phase t ≠ .live) : Normal (e.reduction v op) (v.data t s bits) := by
  rintro _ ⟨_,_,h⟩
  exact stop_ ((Interference.phase_job _).symm.trans (Move.live h))

end Session

end ViveProofs.Scheduling.Admission.Dynamic
