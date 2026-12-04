-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Trace

namespace ViveProofs.Scheduling.Admission.Dynamic.Engine
open Vive.Core Reference

open Machine (Frame Continuation Stop)
open ViveProofs.Concurrency.Serial (Known)
variable {e : Engine σ} {p : Checked} {pol : RunPolicy} {f : Frame}
open Interleaving (gather)
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Concurrency
open Confluence (Job Thread)
open Interference (Move)
open Serial (pulse Steps current final stop parked resumed enabled)
variable {cfg : RunOptions} {x : Memory × σ}

def look : Job → Option Frame
  | .done _ => none
  | .live a => some a.frame
  | .join _ _ l r => match Interference.turn 0 l r with
    | .child .left => look l
    | .child .right => look r
    | _ => none

theorem live (seen : look q = some f) : Interference.phase q = .live := by
  cases q <;> first | rfl | cases seen

def Seeks (act : Interference.Action σ) (s : Job × σ) (n : Nat) (f : Frame) (z : σ) :=
  ∃ q, Steps act s n (q,z) ∧ look q = some f

namespace Seeks
variable {act : Interference.Action σ} {z : σ}

theorem here (pick_ : look q = some f) : Seeks act (q,z) 0 f z := ⟨q,.stop,pick_⟩

theorem before (one : pulse act s t) (more : Seeks act t n f z) : Seeks act s (n+1) f z := by
  obtain ⟨_,go,hit⟩ := more
  exact ⟨_,.next one go,hit⟩

theorem none_ (h : Seeks act (.done out,m) n f z) : False := by
  obtain ⟨_,run,hit⟩ := h
  obtain ⟨_,eq⟩ := Serial.finished run
  cases eq
  cases hit

theorem left (r : Seeks act (l,m) i f z) : Seeks act (.join a site l (.live right),m) i f z := by
  obtain ⟨_,run,hit⟩ := r
  refine ⟨_,Serial.in_left run,?_⟩
  rw [look,Interference.turn,live hit]
  exact hit

theorem right (done : Steps act (l,m) i (stop tag slots u)) (r : Seeks act (.live r',u) j f z) :
    Seeks act (.join a site l (.live r'),m) (i+j) f z := by
  obtain ⟨_,run,hit⟩ := r
  refine ⟨_,Serial.in_right done run,?_⟩
  rw [look,Interference.turn,live hit]
  exact hit

theorem collected (done : Steps act (.live l,m) i (stop t s u)) (done' : Steps act (.live r,u) j (stop t' s' v))
    (next : Seeks act (Confluence.resume a site t t' s s',v) k f z) :
    Seeks act (.join a site (.live l) (.live r),m) (i+j+(k+1)) f z := by
  obtain ⟨_,run,hit⟩ := next
  exact ⟨_,Serial.collected done done' run,hit⟩

end Seeks

end ViveProofs.Scheduling.Admission.Dynamic.Engine
