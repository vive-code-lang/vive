-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Full.Diamond
import ViveProofs.Concurrency.Interference.Sites

/-! Compare the full terminal states of two schedules, including the
    bank and protocol receipts produced by the actual stock runner. -/
namespace ViveProofs.Concurrency.Interference.Full
open Vive.Core Reference Interleaving
open Scheduler (Task World)
open Vive.Compiler.Correspondence
open Confluence (elapsed)

abbrev Stock := Task × World

def Reached (c : Source) (s : Stock) := ∃ ticks, c.run ticks = .ok s
def Edge (c : Source) (x y : Stock) :=
  Reached c x ∧ Scheduling.phase x.1 = .live ∧ ∃ i, Scheduler.step c.graph c.cfg c.policy i x.2 x.1 = .ok y

theorem Reached.next {c : Source} (h : Reached c (t,w)) (one : Scheduler.step c.graph c.cfg c.policy i w t = .ok (u,z)) :
    Reached c (u,z) := by
  obtain ⟨ticks,ran⟩ := h
  refine ⟨ticks++[i],?_⟩
  unfold Source.run at ran ⊢
  rw [Schedule.run_append,ran]
  change Schedule.run _ _ _ t w [i] = _
  rw [Schedule.run,one]
  rfl

structure Connection (c : Source) : Prop where
  ready : Runnable.Throughout c.graph c.cfg c.policy Hosted.closed c.start c.world () (fun _ _ => true)
  legal : ∀ {t w}, Reached c (t,w) → Safe t ∧ Independent (Scheduler.active c.graph c.cfg c.policy) w t

theorem Connection.diamond (h : Connection c) : Diamond (Edge c) := by
  rintro ⟨t,w⟩ ⟨u,n⟩ ⟨v,z⟩ ⟨prior,_,i,a⟩ ⟨_,_,j,b⟩
  have pa := prior.next a
  have pb := prior.next b
  rcases Full.diamond a b (h.legal prior).2 (h.legal pa).1 (h.legal pb).1 with ⟨rfl,rfl⟩ | ⟨lu,lv,t,m,l,r⟩
  · exact .inl rfl
  · exact .inr ⟨(t,m),⟨pa,lu,j,l⟩,pb,lv,i,r⟩

private theorem walk {c : Source} (prior : Reached c (t,w))
    (ran : Schedule.run c.graph c.cfg c.policy t w ticks = .ok (u,z)) :
    Chain (Edge c) (t,w) (elapsed c.graph c.cfg c.policy t w ticks) (u,z) := by
  induction ticks generalizing t w with
  | nil => cases ran; exact .stop
  | cons tick rest ih =>
    by_cases live : Scheduling.phase t = .live
    · obtain ⟨⟨s,v⟩,one,tail⟩ := Result.bind_ok ran
      simp only [elapsed,Confluence.observe,if_pos live,one]
      exact .next ⟨prior,live,tick,one⟩ (ih (prior.next one) tail)
    · cases t <;> try contradiction
      rw [Schedule.idle] at ran
      cases ran
      simp only [elapsed,Confluence.observed_idle]
      exact .stop

theorem path {c : Source} (ran : c.run ticks = .ok (u,z)) : Chain (Edge c) (c.start,c.world) (c.time ticks) (u,z) :=
  walk ⟨[],rfl⟩ ran

theorem terminal {c : Source} : Normal (Edge c) (.returned stop hs bs,w) := by
  rintro _ ⟨_,live,_⟩
  cases stop <;> contradiction

theorem Connection.result (h : Connection c) (first : c.run xs = .ok (.returned stop hs bs,w))
    (run : c.run ys = .ok (u,z)) :
    (∀ {s held banks}, u = .returned s held banks → c.time xs ≤ ys.length) ∧
      (c.time xs ≤ ys.length → (u,z) = (.returned stop hs bs,w)) :=
  Interference.compare (observe := Prod.mk) h.diamond (fun _ _ _ _ => terminal) path first run

theorem Connection.run (h : Connection c) (first : c.run xs = .ok (.returned stop hs bs,w)) (budget : c.time xs ≤ ys.length) :
    c.run ys = .ok (.returned stop hs bs,w) := by
  obtain ⟨_,_,run⟩ := h.ready.stock ys
  rw [(h.result first run).2 budget] at run
  exact run

theorem Connection.execute (h : Connection (Source.entry p cfg policy q args m))
    (first : (Source.entry p cfg policy q args m).run xs = .ok (.returned stop hs bs,w))
    (budget : (Source.entry p cfg policy q args m).time xs ≤ fuel) :
    Scheduler.execute p q args (Runnable.grants q) cfg policy fuel m = .ok (Scheduler.report stop hs bs w) :=
  Schedule.executed_iff.mpr ⟨_,_,_,_,h.run first (ys := List.range fuel) (by simpa using budget),rfl⟩

end ViveProofs.Concurrency.Interference.Full
