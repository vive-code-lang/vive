-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Confluence.Order
import Vive.Compiler.Correspondence.Scheduling.Routing

/-! Two different selector ticks on a live scoped task either select the
    same transition, or they can run in either order. In the latter case
    the same ticks in reverse order select the same pair of transitions,
    including when one of the two workers finishes. -/
namespace ViveProofs.Concurrency.Interference
open Vive.Core Reference
open Confluence (Thread Job resume)
open Vive.Compiler.Correspondence.Scheduling (Phase Turn)

abbrev Action (σ : Type) := Thread → σ → Result (Job × σ)

def phase : Job → Phase
  | .done (.fault _) => .fault
  | .done (.returned ok _) => .done ok
  | _ => .live

abbrev turn (tick : Nat) (l r : Job) := Vive.Compiler.Correspondence.Scheduling.choose tick (phase l) (phase r)

def Clean : Job → Prop
  | .done (.fault _) => False
  | .join _ _ l r => Clean l ∧ Clean r
  | _ => True

theorem Clean.ok (h : Clean j) : phase j ≠ .fault := by
  cases j with
  | done s => cases s <;> intro g <;> contradiction
  | live | join => intro g; contradiction

inductive Move (f : Action σ) : Nat → Job → σ → Job → σ → Prop where
  | act (ran : f a m = .ok (u,z)) : Move f i (.live a) m u z
  | collect : Move f i (.join a site (.done (.returned l xs)) (.done (.returned r ys))) m (resume a site l r xs ys) m
  | left (chose : turn i l r = .child .left) (step : Move f (i/2) l m u z) :
      Move f i (.join a site l r) m (.join a site u r) z
  | right (chose : turn i l r = .child .right) (step : Move f (i/2) r m v z) :
      Move f i (.join a site l r) m (.join a site l v) z

theorem Move.live (h : Move f i t m u z) : phase t = .live := by cases h <;> rfl

theorem Move.unique (s : Move f i t m u z) (h : Move f i t m v w) : u = v ∧ z = w := by
  induction s generalizing v w with
  | act x => cases h with | act y => cases x.symm.trans y; exact ⟨rfl,rfl⟩
  | collect => cases h <;> first | contradiction | exact ⟨rfl,rfl⟩
  | left chosen _ ih =>
    cases h with
    | collect => contradiction
    | left _ r => obtain ⟨rfl,rfl⟩ := ih r; exact ⟨rfl,rfl⟩
    | right bad => rw [chosen] at bad; contradiction
  | right chosen _ ih =>
    cases h with
    | collect => contradiction
    | right _ r => obtain ⟨rfl,rfl⟩ := ih r; exact ⟨rfl,rfl⟩
    | left bad => rw [chosen] at bad; contradiction

/-- Concurrent leaf steps can be taken in either order, preserving
    their respective successor tasks and the common resulting store. -/
def Commute (f : Action σ) (a b : Thread) (m : σ) :=
  ∀ {u v n z}, f a m = .ok (u,n) → f b m = .ok (v,z) →
    ∃ w, f b n = .ok (v,w) ∧ f a z = .ok (u,w)

def leaves : Job → List Thread
  | .live a => [a]
  | .done _ => []
  | .join _ _ l r => leaves l ++ leaves r

def Between (f : Action σ) (l r : Job) (m : σ) := ∀ a ∈ leaves l, ∀ b ∈ leaves r, Commute f a b m

def Independent (f : Action σ) (m : σ) : Job → Prop
  | .join _ _ l r => Independent f m l ∧ Independent f m r ∧ Between f l r m
  | _ => True

private theorem Move.withActor {f : Action σ} (s : Move f i t m u z) (act : f a m = .ok (v,n))
    (ok : ∀ b ∈ leaves t, Commute f a b m) :
    ∃ w, Move f i t n u w ∧ f a z = .ok (v,w) := by
  induction s with
  | act move =>
    obtain ⟨w,one,two⟩ := ok _ List.mem_cons_self act move
    exact ⟨w,.act one,two⟩
  | collect => exact ⟨_,.collect,act⟩
  | left chosen _ ih =>
    obtain ⟨w,s,h⟩ := ih act (fun b hb => ok b (List.mem_append_left _ hb))
    exact ⟨w,.left chosen s,h⟩
  | right chosen _ ih =>
    obtain ⟨w,s,h⟩ := ih act (fun b hb => ok b (List.mem_append_right _ hb))
    exact ⟨w,.right chosen s,h⟩

theorem Move.swap (left : Move f i l m u n) (right : Move f j r m v z) (ok : Between f l r m) :
    ∃ w, Move f j r n v w ∧ Move f i l z u w := by
  induction left with
  | act one =>
    obtain ⟨w,s,h⟩ := right.withActor one (ok _ List.mem_cons_self)
    exact ⟨w,s,.act h⟩
  | collect => exact ⟨_,right,.collect⟩
  | left chosen _ ih =>
    obtain ⟨w,s,h⟩ := ih right (fun a ha => ok a (List.mem_append_left _ ha))
    exact ⟨w,s,.left chosen h⟩
  | right chosen _ ih =>
    obtain ⟨w,s,h⟩ := ih right (fun a ha => ok a (List.mem_append_right _ ha))
    exact ⟨w,s,.right chosen h⟩

private theorem stillLeft (lrun : phase l = .live) (rrun : phase r = .live)
    (chosen : turn tick l r = .child .left) (end_ : phase v ≠ .fault) : turn tick l v = .child .left := by
  cases x : phase v <;> simp_all [turn,Vive.Compiler.Correspondence.Scheduling.choose]

private theorem stillRight (lrun : phase l = .live) (rrun : phase r = .live)
    (chosen : turn tick l r = .child .right) (end_ : phase u ≠ .fault) : turn tick u r = .child .right := by
  cases x : phase u <;> simp_all [turn,Vive.Compiler.Correspondence.Scheduling.choose]

private theorem cross (lc : turn i l r = .child .left) (rc : turn j l r = .child .right)
    (ls : Move f (i/2) l m u n) (rs : Move f (j/2) r m v z) (ok : Between f l r m) (left : Clean u) (right : Clean v) :
    ∃ after t, Move f j (.join a site u r) n t after ∧ Move f i (.join a site l v) z t after := by
  obtain ⟨_,rstep,lstep⟩ := ls.swap rs ok
  exact ⟨_,_,.right (stillRight ls.live rs.live rc left.ok) rstep,.left (stillLeft ls.live rs.live lc right.ok) lstep⟩

theorem Move.diamond (s : Move f i t m u n) (h : Move f j t m v z)
    (ok : Independent f m t) (left : Clean u) (right : Clean v) :
    (u = v ∧ n = z) ∨ ∃ after next, Move f j u n next after ∧ Move f i v z next after := by
  induction s generalizing j v z with
  | act x => cases h with | act y => cases x.symm.trans y; exact .inl ⟨rfl,rfl⟩
  | collect => cases h <;> first | contradiction | exact .inl ⟨rfl,rfl⟩
  | left chose s ih =>
    cases h with
    | collect => contradiction
    | right pick r => exact .inr (cross chose pick s r ok.2.2 left.1 right.2)
    | left pick r =>
      rcases ih r ok.1 left.1 right.1 with ⟨rfl,rfl⟩ | ⟨_,_,rs,ls⟩
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨_,_,.left (by simpa only [turn,s.live,rs.live] using pick) rs,
          .left (by simpa only [turn,s.live,ls.live] using chose) ls⟩
  | right chose s ih =>
    cases h with
    | collect => contradiction
    | left pick r =>
      obtain ⟨_,_,rs,ls⟩ := cross pick chose r s ok.2.2 right.1 left.2
      exact .inr ⟨_,_,ls,rs⟩
    | right pick r =>
      rcases ih r ok.2.1 left.2 right.2 with ⟨rfl,rfl⟩ | ⟨_,_,rs,ls⟩
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨_,_,.right (by simpa only [turn,s.live,rs.live] using pick) rs,
          .right (by simpa only [turn,s.live,ls.live] using chose) ls⟩

end ViveProofs.Concurrency.Interference
