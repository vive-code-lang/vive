-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Timing
import ViveProofs.Scheduling.Admission.Dynamic.Infinite
import ViveProofs.Scheduling.Copies.Stream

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
open Vive.Compiler.Correspondence.Scheduling (driven Diverges)

theorem Plays.prefix (h : Plays d p cfg policy path stream) (n : Nat) :
    ∃ ts : List Nat, ts.length = n ∧ Script d p cfg policy (path 0).1 (path 0).2 (stream 0) ts (path n).1 (path n).2 (stream n) := by
  induction n with
  | zero => exact ⟨[],rfl,.nil⟩
  | succ n ih =>
    obtain ⟨ts,len,past⟩ := ih
    obtain ⟨_,i,step,eq⟩ := h n
    rw [eq]
    exact ⟨ts ++ [i],by simp [len],past.append (.cons step .nil)⟩

namespace Session
variable (e : Session σ)

abbrev begin_ := (e.start,e.initial)
abbrev endless := Endless e.driver e.graph e.cfg e.policy e.begin_

def Never (b : Bits) := ∀ {ticks t w z}, e.path b ticks t w z → phase t = .live

/-- An infinite sequence of live hosted turns on the specified
    worker order. The grant stream advances exactly at a request. -/
def Forever (b : Bits) (ticks : Nat → Nat) :=
  ∃ states : Trace σ, ∃ grants : Nat → Bits, states 0 = e.begin_ ∧ grants 0 = b ∧ ∀ i,
    phase (states i).1 = .live ∧ e.step (ticks i) (states i).2 (states i).1 (grants i) = .ok (states (i+1)) ∧
      grants (i+1) = (grants i).next (asked (ticks i) (states i).1)

variable {e : Session σ}

theorem Forever.endless (h : e.Forever b order) : e.endless b := by
  obtain ⟨states,grants,start_,initial_,step⟩ := h
  exact ⟨states,grants,start_,initial_,fun i => ⟨(step i).1,_,(step i).2⟩⟩

theorem Forever.stock (h : e.Forever b id) :
    ∃ votes : Bits, Copies.Stream e.driver e.graph e.cfg e.policy (timed votes) e.begin_ := by
  obtain ⟨states,grants,init,_,move⟩ := h
  exact ⟨fun i => grants i 0,states,init,fun i => ⟨(move i).1,(move i).2.1⟩⟩

def Enabled (e : Session σ) (b : Bits) :=
  ∀ {ticks t w z}, e.path b ticks t w z → ∀ i, ∃ u s, e.step i w t z = .ok (u,s)

/-- If every prefix remains live and admits another turn, a
    compatible path exists for every infinite worker order. -/
theorem Never.driven (h : e.Never b) (ok : e.Enabled b) (order : Nat → Nat) : e.Forever b order := by
  let P := {x : (Task × World × σ) × Bits // ∃ ts, e.path b ts x.1.1 x.1.2 x.2}
  have step (i : Nat) (s : P) : ∃ t : P, phase s.val.1.1 = .live ∧
      e.step (order i) s.val.1.2 s.val.1.1 s.val.2 = .ok t.val.1 ∧ t.val.2 = s.val.2.next (asked (order i) s.val.1.1) := by
    obtain ⟨ts,past⟩ := s.property
    obtain ⟨u,w,go⟩ := ok past (order i)
    let suffix := s.val.2.next (asked (order i) s.val.1.1)
    exact ⟨⟨((u,w),suffix),ts ++ [order i],past.append (.cons go .nil)⟩,h past,go,rfl⟩
  let series : Nat → P := Nat.rec ⟨(e.begin_,b),[],.nil⟩ (fun i s => (step i s).choose)
  exact ⟨fun i => (series i).val.1,fun i => (series i).val.2,rfl,rfl,fun i => (step i (series i)).choose_spec⟩

theorem Never.always (h : e.Never b) (ready : e.ready e.start e.initial) (order : Nat → Nat) : e.Forever b order :=
  h.driven (fun path i => ((seen (e := e) path).ready ready).now i _) order

theorem Never.forever (h : e.Never b) (ready : e.Model) (order : Nat → Nat) : e.Forever b order :=
  h.always ready.available order

theorem bounded (fixed : ∀ ts : List Nat, ts.length = n → ∃ t s r, e.path b ts t s r ∧ phase t ≠ .live) :
    ¬e.endless b := by
  rintro ⟨path,grants,init,src,raw⟩
  obtain ⟨ts,len,run⟩ := raw.prefix n
  rw [init,src] at run
  obtain ⟨_,_,_,stop_,no⟩ := fixed ts len
  have end_ := (Prod.mk.inj (run.unique stop_)).1
  have live := (raw n).1
  rw [end_] at live
  exact no live

theorem Exact.terminates (done : e.Exact b n ans mem r) : ¬e.endless b := by
  apply bounded (n := n)
  intro ts len
  obtain ⟨_,_,_,run,_⟩ := done.complete (Nat.le_of_eq len.symm)
  exact ⟨_,_,_,run,by cases ans <;> intro bad <;> cases bad⟩

theorem Model.stopped (ok : e.Model) (path_ : e.path b ticks u z r) (done : phase u ≠ .live) :
    ∃ ans, e.Finished b ticks ans z.1.memory r := by
  cases u <;> try contradiction
  obtain ⟨_,_,_,_,kept⟩ := ok.history path_
  obtain ⟨w,h⟩ := z
  change h = e.host at kept
  subst h
  exact ⟨_,_,_,w,path_,rfl⟩

end Session

end ViveProofs.Scheduling.Admission.Dynamic
