-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Full.Visit
import ViveProofs.Concurrency.Interference.Diamond
import ViveProofs.Concurrency.Confluence.Projection

/-! Compare actual tasks and worlds, including held grants, bank
    epochs and allocated identifiers. An explicit fault may occur in
    the outer task once its children have been collected. -/
namespace ViveProofs.Concurrency.Interference.Full
open Vive.Core Reference
open Scheduler (Task visit)
open Vive.Compiler.Correspondence
open Scheduling (Branch)
open Confluence (childLeft childRight)

def Safe : Task → Prop
  | .joining _ _ _ l r => Routing.clean l ∧ Routing.clean r
  | _ => True

theorem safe (h : Routing.clean t) : Safe t := by cases t <;> first | trivial | exact h

def Rectangle (f g : Handler σ) (i j : Nat) (u : Task) (n : σ) (v : Task) (z : σ) :=
  (u = v ∧ n = z) ∨
    (Scheduling.phase u = .live ∧ Scheduling.phase v = .live ∧
      ∃ t s, visit g j n u = .ok (t,s) ∧ visit f i z v = .ok (t,s))

theorem Rectangle.symm (square : Rectangle f g i j u n v z) : Rectangle g f j i v z u n := by
  rcases square with ⟨rfl,rfl⟩ | ⟨p,q,t,m,h,k⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨q,p,t,m,k,h⟩

private theorem reselect {b : Branch} (take : b.selected i t) (live : Scheduling.phase u = .live) : b.selected i u := by
  obtain ⟨_,_,_,side,_⟩ := b
  cases side
  · simpa only [Branch.selected,Scheduling.turn,childLeft take,live] using take
  · simpa only [Branch.selected,Scheduling.turn,childRight take,live] using take

private theorem placement (b : Branch) : Scheduling.phase (b.place u) = .live := by
  obtain ⟨_,_,_,side,_⟩ := b
  cases side <;> rfl

private theorem Rectangle.lift (b : Branch) (ai : b.selected i t) (aj : b.selected j t)
    (h : Rectangle f g (i/2) (j/2) u n v z) : Rectangle f g i j (b.place u) n (b.place v) z := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,t,m,p,q⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨placement b,placement b,b.place t,m,nested (reselect aj x) p,nested (reselect ai y) q⟩

private theorem completed (same : ∀ side, Scheduling.turn i l r ≠ .child side)
    (first : visit f i w (.joining a site cut l r) = .ok (u,n)) (last : visit g j w (.joining a site cut l r) = .ok (v,z)) :
    Rectangle f g i j u n v z := by
  obtain ⟨rfl,move⟩ := settled same first
  rw [move] at last
  cases last
  exact .inl ⟨rfl,rfl⟩

private theorem cross {a : Scheduler.Activation} (li : Scheduling.turn i l r = .child .left) (rj : Scheduling.turn j l r = .child .right)
    (one : visit f i w (.joining a site cut l r) = .ok (u,n)) (two : visit g j w (.joining a site cut l r) = .ok (v,z))
    (ok : Across f g l r w) (left : Safe u) (right : Safe v) : Rectangle f g i j u n v z := by
  obtain ⟨t,rfl,ls⟩ := Routing.moved ⟨a,site,cut,.left,r⟩ li one
  obtain ⟨s,rfl,rs⟩ := Routing.moved ⟨a,site,cut,.right,l⟩ rj two
  obtain ⟨end_,rstep,lstep⟩ := ok.swap ls rs
  have rhs := stillRight (childLeft li) (childRight rj) rj (Routing.nonfault left.1)
  have lhs := stillLeft (childLeft li) (childRight rj) li (Routing.nonfault right.2)
  exact .inr ⟨rfl,rfl,.joining a site cut t s,end_,nested (b := ⟨a,site,cut,.right,t⟩) rhs rstep,
    nested (b := ⟨a,site,cut,.left,s⟩) lhs lstep⟩

theorem rectangle (sub : Included f g) (one : visit f i w t = .ok (u,n)) (two : visit g j w t = .ok (v,z))
    (ok : IndependentFrom f g w t) (rev : IndependentFrom g f w t) (left : Safe u) (right : Safe v) : Rectangle f g i j u n v z := by
  induction t generalizing i j u v with
  | active => cases (sub one).symm.trans two; exact .inl ⟨rfl,rfl⟩
  | returned => cases one; cases two; exact .inl ⟨rfl,rfl⟩
  | joining a site cut l r il ir =>
    cases first : Scheduling.turn i l r with
    | collect | propagate => exact completed (fun _ => by rw [first]; simp) one two
    | child s =>
      cases last : Scheduling.turn j l r with
      | collect | propagate => exact (completed (fun _ => by rw [last]; simp) two one).symm
      | child d =>
        cases s <;> cases d
        · let b : Branch := ⟨a,site,cut,.left,r⟩
          obtain ⟨_,rfl,h⟩ := Routing.moved b first one
          obtain ⟨_,rfl,k⟩ := Routing.moved b last two
          exact Rectangle.lift b first last (il h k ok.1 rev.1 (safe left.1) (safe right.1))
        · exact cross first last one two ok.2.2 left right
        · exact (cross last first two one rev.2.2 right left).symm
        · let b : Branch := ⟨a,site,cut,.right,l⟩
          obtain ⟨_,rfl,h⟩ := Routing.moved b first one
          obtain ⟨_,rfl,k⟩ := Routing.moved b last two
          exact Rectangle.lift b first last (ir h k ok.2.1 rev.2.1 (safe left.2) (safe right.2))

abbrev Square (f : Handler σ) := Rectangle f f

theorem diamond (one : visit f i w t = .ok (u,n)) (two : visit f j w t = .ok (v,z))
    (ok : Independent f w t) (left : Safe u) (right : Safe v) : Square f i j u n v z :=
  rectangle (fun h => h) one two ok ok left right

end ViveProofs.Concurrency.Interference.Full
