-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeProtocol.Projected.Frame

/-! Each successful callback pair decreases the remaining search budget.
    Either refusal returns the current policy and its exact memory effects. -/
namespace ViveProofs.Libraries.Authored.DequeProtocol.Projected
open Vive.Core Reference Library Collection IndexedSort
open scoped WordDeque.Transfer.Loop

variable {p : Checked} {q : CheckedProc}
variable (g : Kernel rs p q ty) (s : Search) (needle : Value) (x y : State)
local notation "passes" => reaches p q s.toRequest needle
local notation "item" => s.ring.at_ s.scan.logical
local notation "queried" => pending s needle x none none true

private theorem declined (bad : g.project.cert.fallible)
    (h : Order.delivered g.project.cert s.policy item x y none) :
    passes 5 queried x.mem ⟨y,none⟩ := by
  obtain ⟨_,sub⟩ := Order.refused g.project.cert s.policy item needle x y bad h
  obtain ⟨_,stop⟩ := refuse g s needle y none
  have clean := stop.before ((step (g.body.site 16) (unlend s needle y none none)).trans
    (Library.jump (g.body.site 17)))
  exact ⟨_,g.project.call (s:=queried) (g.body.site 5) rfl sub (Nat.le_refl _) (by restoreDeque) clean⟩

private theorem acquired (k : Key g.key needle) (ready : g.key.Ready needle)
    (h : Order.delivered g.project.cert s.policy item x y k.value)
    (next : passes 7 (pending s needle y k.value k.order false) y.mem out) :
    passes 5 queried x.mem out := by
  obtain ⟨_,sub⟩ := Order.ranked g.project.cert s.policy item needle x y k ready h
  obtain ⟨_,rest⟩ := next
  have clean := rest.before (step (g.body.site 6) (unlend s needle y k.value k.order))
  exact ⟨_,g.project.call (s:=queried) (g.body.site 5) rfl sub (Nat.le_refl _) (by restoreDeque) clean⟩

include g in
private theorem visit (yes : s.scan.active) (next : passes 5 queried x.mem out) :
    passes 1 (loop s needle x) x.mem out := by
  have sub := g.probe.cert.executes {s with mem:=x.mem}
  rw [Search.probe,if_pos yes] at sub
  obtain ⟨_,rest⟩ := next
  exact ⟨_,g.probe.call (s:=loop s needle x) (g.body.site 1)
    rfl sub (Nat.le_refl _) (by restoreDeque) (rest.before (Library.jump (g.body.site 2)))⟩

include g in
private theorem exhausted (no : ¬s.scan.active) :
    passes 1 (loop s needle x) x.mem ⟨x,s.answer⟩ := by
  have sub := g.probe.cert.executes {s with mem:=x.mem}
  rw [Search.probe,if_neg no] at sub
  obtain ⟨_,rest⟩ := finish g s needle x no
  exact ⟨_,g.probe.call (s:=loop s needle x) (g.body.site 1) rfl sub (Nat.le_refl _) (by restoreDeque) rest⟩

variable (f : Model g.key needle σ)

private theorem search (cursor : Search) (start : σ) (h : Premises g cursor.toRequest f) :
    reaches p q cursor.toRequest needle 1 (loop cursor needle (f.observe start))
      (f.observe start).mem (run f cursor start) := by
  rw [run]
  let src := f.observe start
  by_cases a : cursor.scan.active
  · rw [dif_pos a]
    apply visit g cursor needle src a
    have inside := (Scan.Valid.probe cursor.scan cursor.valid cursor.sound a).1
    have valid := h.callbacks start _ inside
    cases act : f.visit start cursor.scan.logical with
    | refused t =>
      rw [act] at valid
      exact declined g cursor needle src t valid.1 valid.2
    | acquired t k settled =>
      rw [act] at valid
      apply acquired g cursor needle src t k h.ready valid.1
      cases settled with
      | error u =>
        exact retire cursor needle t g.settle (g.body.site 7) u k.value k.order valid.2
          (refuse g cursor needle u k.order)
      | ok b =>
        have repeat_ := search (cursor.advance a k.order.toNat) b h
        exact retire cursor needle t g.settle (g.body.site 7) (f.observe b) k.value k.order valid.2
          (resume g cursor needle (f.observe b) a k repeat_)
  · rw [dif_neg a]; exact exhausted g cursor needle src a
termination_by cursor.scan.budget
decreasing_by apply Search.smaller

def spec (r : Ring.Request) (start : σ) : Adapter.Call :=
  let src := f.observe start
  let out := run f (Search.begin_ r) start
  ⟨fields r needle ⟨src,none⟩,src.mem,r.policy,0,out.answer.isSome,fields r needle out,out.state.mem⟩

theorem executes (r : Ring.Request) (start : σ) (h : Premises g r f) :
    ∃ n, (spec g needle f r start).runs p q n := by
  let src := f.observe start
  let args := fields r needle ⟨src,none⟩
  let first := args ++ Array.replicate 5 none
  have opened := g.start.cert.executes {r with mem:=src.mem}
  obtain ⟨_,rest⟩ := search g needle f (Search.begin_ r) start h
  unfold Adapter.Call.runs spec
  rw [Machine.frame,entry_vacant_locals g.body.vacant]
  exact ⟨_,g.start.call (s:=first) (g.body.site 0) rfl opened (Nat.le_refl _) (by restoreDeque) rest⟩

end ViveProofs.Libraries.Authored.DequeProtocol.Projected
