-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Birth.Calls

namespace Vive.Core.Reference.BankLifetime
namespace Birth

open Scheduler (Activation World Task)
open Table (Flow)
open Linked (Each)
open Linked.Typed (shaped)
open Interleaving (hit)
variable {a : Activation} {p : Checked} {t : Task}

theorem Active.advance (plan : Covers p) (h : Active p need a) (ran : Scheduler.active p cfg policy a w = .ok (t,z))
    (typed : shaped p a) (after : Each (shaped p) t) : Tree p need t ∧ Path p (.active a) w t z := by
  have site := getElem?_pos a.frame.proc.code a.frame.pc h.pc
  generalize a.frame.proc.code[a.frame.pc]'h.pc = instr at site
  cases instr with
  | ret => exact h.ret site after ran
  | fault =>
    simp only [Scheduler.active,Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,pure_bind] at ran
    cases ran
    exact ⟨.fault,Flow.vacate _ _⟩
  | jump target =>
    simp only [Scheduler.active,Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,pure_bind] at ran
    cases ran
    have room : target < a.frame.proc.code.size := by simpa [Interleaving.Schedule.bounds] using h.code.bounds site
    have edge := of_decide_eq_true (h.code.action site)
    exact ⟨.live (h.here rfl room rfl rfl rfl),(narrow (fun i member => (edge i member).1)).left _⟩
  | step op y n =>
    have kind := h.code.operation site
    unfold permitted at kind
    split at kind
    · exact h.raw site (h.code.issue .alloc site ran)
    · exact h.raw site (h.code.issue .words site ran)
    · exact h.raw site (h.code.bank site h.size ran)
    · exact h.raw site (h.code.reserve site ran)
    · exact h.raw site (h.code.protocol site ran)
    · exact h.raw site (h.code.choice site ran)
    · exact h.raw site (h.code.move site h.size ran)
    · exact h.raw site (h.code.drop site ran)
    · exact h.launch plan site ran
    · exact h.call plan site typed ran
    · exact h.raw site (h.code.plain site kind ran after)

private def Selected (p : Checked) (limit : σ → Nat) (go : Activation → σ → Result (Task × σ)) :=
  ∀ {need a z t w}, Active p need a → go a z = .ok (t,w) → shaped p a → Each (shaped p) t →
    Tree p need t ∧ Flow (tracked p (.active a)) (limit z) (tracked p t) (limit w)

private theorem select (plan : Covers p) :
    Selected p (fun wh : World × σ => wh.1.nextBank) (Interleaving.Hosted.select driver p cfg policy launch) := by
  rintro need a ⟨w,host⟩ t ⟨z,after⟩ here ran pre post
  obtain ⟨used,move⟩ := Linked.activity_of_select ran
  cases move with
  | ordinary raw => exact here.advance plan raw pre post
  | waiting => exact ⟨.live here,.same _ _⟩
  | returned _ _ resolved native _ =>
    have h := (plan.body (Interleaving.Hosted.found resolved)).1
    simp [native] at h

private theorem Tree.visit (before : Tree p need t) (handles : Selected p limit go)
    (ran : Scheduler.visit go tick w t = .ok (u,z)) (from_ : Each (shaped p) t) (check : Each (shaped p) u) :
    Tree p need u ∧ Flow (tracked p t) (limit w) (tracked p u) (limit z) := by
  induction before generalizing tick u z with
  | live current => exact handles current ran from_ check
  | returned ok => cases ran; exact ⟨.returned ok,.same _ _⟩
  | fault => cases ran; exact ⟨.fault,.same _ _⟩
  | @fork _ v _ _ _ site parent resume reserve l r il ir =>
    rw [Scheduler.visit.eq_def] at ran
    dsimp only at ran
    split at ran
    · cases ran; exact ⟨.fault,.vacate _ _⟩
    · cases ran; exact ⟨.fault,.vacate _ _⟩
    · rename_i lt xs _ _ rt ys _ _
      obtain ⟨_,_,done⟩ := Result.bind_ok ran
      cases done
      cases l with
      | returned left =>
        cases r with
        | returned right =>
          refine ⟨.live (parent.here rfl (resume _ _) (by simp [Scheduler.restore_size]) rfl rfl),?_⟩
          have flow := merged (s := v.frame.slots) (banks := v.banks) (tail := callers p v.stack v.saved)
            (xs := xs) (ys := ys) (n := limit w) site.separate reserve.1 left right
          simp only [←CallSlots.restore_eq] at flow
          exact flow.trans ((narrow (fun i member => ((reserve.2 lt rt) i member).1)).left _)
    · split at ran
      all_goals try split at ran
      all_goals
        obtain ⟨⟨t,z⟩,did,done⟩ := Result.bind_ok ran
        cases done
        first
        | obtain ⟨next,flow⟩ := il did from_.1 check.1
          exact ⟨.fork parent resume reserve next r,flow.left _⟩
        | obtain ⟨next,flow⟩ := ir did from_.2 check.2
          exact ⟨.fork parent resume reserve l next,(flow.left _).right _⟩


theorem Tree.step (before : Tree p need t) (plan : Covers p)
    (ran : Interleaving.Hosted.step driver p cfg policy tick (w,host) t admit = .ok (u,z,after))
    (pre : Each (shaped p) t) (post : Each (shaped p) u) : Tree p need u ∧ Path p t w u z :=
  before.visit (w := (w,host)) (z := (z,after)) (select plan) ran pre post

end Birth

end Vive.Core.Reference.BankLifetime
