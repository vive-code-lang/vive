-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Turn

/-! Two completed communicating runs have identical raw outcomes
    and the same number of productive turns when the enabled
    actions of distinct workers commute. Waiting ticks may vary. -/
namespace ViveProofs.Concurrency.Communication
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)

open Vive.Compiler.Correspondence
open Interference (Source Chain Diamond Normal)
open Interference.Full (Reached Stock)

def Edge (c : Source) (x y : Stock) :=
  Reached c x ∧ Scheduling.phase x.1 = .live ∧ ∃ i, Scheduler.visit (productive c.graph c.cfg c.policy) i x.2 x.1 = .ok y

def count (c : Source) := turns c.graph c.cfg c.policy c.start c.world

def Governed (p : Checked) (w : World) (t : Task) := ∃ (plan : Authority.Plan p) (id : Nat) (d : Vive.Standard.Territory) (q : CheckedProc), Authority.Ready plan id w.protocols d q t

abbrev Permission (c : Source) := ∀ {t w}, Reached c (t,w) → Governed c.graph w t

structure Connection (c : Source) : Prop where
  progress : Runnable.Throughout c.graph c.cfg c.policy Hosted.closed c.start c.world () (fun _ _ => true)
  grants : Permission c
  legal : ∀ {t w}, Reached c (t,w) → Interference.Full.Safe t ∧ Interference.Full.Independent (productive c.graph c.cfg c.policy) w t

theorem Connection.diamond (h : Connection c) : Diamond (Edge c) := by
  rintro ⟨t,w⟩ ⟨u,n⟩ ⟨v,z⟩ ⟨prior,_,i,a⟩ ⟨_,_,j,b⟩
  have pa := prior.next (step_iff.mp a).1
  have pb := prior.next (step_iff.mp b).1
  rcases Interference.Full.diamond a b (h.legal prior).2 (h.legal pa).1 (h.legal pb).1 with ⟨rfl,rfl⟩ | ⟨lu,lv,t,m,l,r⟩
  · exact .inl rfl
  · exact .inr ⟨(t,m),⟨pa,lu,j,l⟩,pb,lv,i,r⟩

theorem terminal {c : Source} : Normal (Edge c) (.returned stop hs bs,w) := by
  rintro _ ⟨_,no,_⟩
  cases stop <;> contradiction

private theorem walk {c : Source} (permit : Permission c) (prior : Reached c (t,w))
    (ran : Schedule.run c.graph c.cfg c.policy t w ticks = .ok (u,z)) :
    Chain (Edge c) (t,w) (turns c.graph c.cfg c.policy t w ticks) (u,z) := by
  induction ticks generalizing t w with
  | nil => cases ran; exact .stop
  | cons i rest ih =>
    by_cases live : Scheduling.phase t = .live
    · obtain ⟨⟨s,v⟩,one,tail⟩ := Result.bind_ok ran
      simp only [turns,live,ne_eq,not_true_eq_false,if_false,one]
      by_cases wait : Waiting.blocked c.cfg w.protocols t i
      · obtain ⟨_,_,_,_,held⟩ := permit prior
        cases (Waiting.blocked_step held wait).symm.trans one
        simpa [wait] using ih prior tail
      · rw [if_neg wait]
        exact .next ⟨prior,live,i,step_iff.mpr ⟨one,wait⟩⟩ (ih (prior.next one) tail)
    · cases t <;> try contradiction
      rw [Schedule.idle] at ran
      cases ran
      simp only [turns,if_pos live]
      exact .stop

theorem Permission.path (permit : Permission c) (ran : c.run ticks = .ok (u,z)) :
    Chain (Edge c) (c.start,c.world) (count c ticks) (u,z) :=
  walk permit ⟨[],rfl⟩ ran

theorem Connection.path (conn : Connection c) (ran : c.run ticks = .ok (u,z)) :
    Chain (Edge c) (c.start,c.world) (count c ticks) (u,z) :=
  Permission.path conn.grants ran

theorem Connection.unique (conn : Connection c) (first : c.run xs = .ok (.returned stop hs bs,w))
    (second : c.run ys = .ok (.returned s h b,z)) :
    count c xs = count c ys ∧ (Scheduler.Task.returned s h b,z) = (.returned stop hs bs,w) := by
  obtain ⟨n,len,more⟩ := (conn.path first).remaining conn.diamond terminal (conn.path second)
  obtain ⟨rfl,eq⟩ := more.terminal terminal
  exact ⟨len,eq⟩

end ViveProofs.Concurrency.Communication
