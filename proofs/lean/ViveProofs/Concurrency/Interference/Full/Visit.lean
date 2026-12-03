-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Routing

/-! Factor one actual visit into a handler call at an active frame or
    a transition that leaves the world alone. The latter includes
    collecting a join, propagating a fault and terminal padding. -/
namespace ViveProofs.Concurrency.Interference.Full
open Vive.Core Reference
open Scheduler (Activation Task visit)
open Interleaving.Hosted (focus)
open Vive.Compiler.Correspondence
open Scheduling (Branch)

abbrev Handler (σ : Type) := Activation → σ → Result (Task × σ)

def Exchange (f g : Handler σ) (a b : Activation) (m : σ) :=
  ∀ {u v n z}, f a m = .ok (u,n) → g b m = .ok (v,z) →
    ∃ w, g b n = .ok (v,w) ∧ f a z = .ok (u,w)

def Across (f g : Handler σ) (l r : Task) (m : σ) :=
  ∀ {xs ys a b}, focus xs l = some a → focus ys r = some b → Exchange f g a b m

def IndependentFrom (f g : Handler σ) (m : σ) : Task → Prop
  | .joining _ _ _ l r => IndependentFrom f g m l ∧ IndependentFrom f g m r ∧ Across f g l r m
  | _ => True

abbrev Commutes (f : Handler σ) := Exchange f f
abbrev Siblings (f : Handler σ) := Across f f
abbrev Independent (f : Handler σ) := IndependentFrom f f

theorem nested {b : Branch} (hit : b.selected tick t) (h : visit f (tick/2) w t = .ok (u,z)) :
    visit f tick w (b.place t) = .ok (b.place u,z) := by rw [Branch.visit hit,h]; rfl

theorem settled {f : Handler σ} {l r : Task} (wait : ∀ side, Scheduling.turn i l r ≠ .child side)
    (ran : visit f i w (.joining a site cut l r) = .ok (u,z)) :
    z = w ∧ ∀ {τ : Type} j (s : τ) (g : Handler τ), visit g j s (.joining a site cut l r) = .ok (u,s) := by
  induction l using Scheduling.forms <;> induction r using Scheduling.forms
  all_goals first
    | exact (wait _ rfl).elim
    | cases ran; exact ⟨rfl,fun {_} _ _ _ => rfl⟩
    | obtain ⟨_,joined,finish⟩ := Result.bind_ok ran
      cases finish
      refine ⟨rfl,fun {_} j s g => ?_⟩
      simp only [visit,joined,bind,Except.bind]
      rfl

private def At (f : Handler σ) (i : Nat) (t : Task) (m : σ) (u : Task) (z : σ) :=
  (z = m ∧ ∀ w, visit f i w t = .ok (u,w)) ∨
    ∃ path a next, focus path t = some a ∧ f a m = .ok (next,z) ∧
      ∀ {v s}, f a v = .ok (next,s) → visit f i v t = .ok (u,s)

private theorem At.lift (h : At f (i/2) t m u z) (b : Branch) (take : b.selected i t) :
    At f i (b.place t) m (b.place u) z := by
  rcases h with ⟨same,hold⟩ | ⟨path,a,node,here,one,again⟩
  · exact .inl ⟨same,fun _ => nested take (hold _)⟩
  · let bit := match b.side with | .left => false | .right => true
    refine .inr ⟨bit::path,a,node,?_,one,fun move => nested take (again move)⟩
    obtain ⟨_,_,_,side,_⟩ := b
    cases side <;> exact here

private theorem here (ran : visit f i w t = .ok (u,z)) : At f i t w u z := by
  induction t generalizing i u with
  | active a => exact .inr ⟨[],a,u,rfl,ran,fun move => move⟩
  | returned => cases ran; exact .inl ⟨rfl,fun _ => rfl⟩
  | joining a site cut l r il ir =>
    cases h : Scheduling.turn i l r with
    | child side =>
      cases side
      · let b : Branch := ⟨a,site,cut,.left,r⟩
        obtain ⟨_,rfl,move⟩ := Routing.moved b h ran
        exact At.lift (il move) b h
      · let b : Branch := ⟨a,site,cut,.right,l⟩
        obtain ⟨_,rfl,move⟩ := Routing.moved b h ran
        exact At.lift (ir move) b h
    | collect | propagate =>
      obtain ⟨same,all⟩ := settled (fun _ => by rw [h]; simp) ran
      exact .inl ⟨same,fun s => all i s f⟩

theorem Across.swap (h : Across f g l r m) (ls : visit f i m l = .ok (u,n)) (rs : visit g j m r = .ok (v,z)) :
    ∃ w, visit g j n r = .ok (v,w) ∧ visit f i z l = .ok (u,w) := by
  rcases here ls with ⟨rfl,move⟩ | ⟨_,_,_,left,one,againL⟩
  · exact ⟨z,rs,move _⟩
  rcases here rs with ⟨rfl,move⟩ | ⟨_,_,_,right,two,againR⟩
  · exact ⟨n,move _,ls⟩
  obtain ⟨v,nextR,nextL⟩ := h left right one two
  exact ⟨v,againR nextR,againL nextL⟩

def Included (f g : Handler σ) := ∀ {a w v}, f a w = .ok v → g a w = .ok v

theorem Included.visit (sub : Included f g) (one : Scheduler.visit f i w t = .ok (u,z)) : Scheduler.visit g i w t = .ok (u,z) := by
  induction t generalizing i u with
  | active => exact sub one
  | returned => exact one
  | joining a site cut l r il ir =>
    cases h : Scheduling.turn i l r with
    | child side =>
      cases side
      · let b : Branch := ⟨a,site,cut,.left,r⟩
        obtain ⟨_,rfl,move⟩ := Routing.moved b h one
        exact nested (b := b) h (il move)
      · let b : Branch := ⟨a,site,cut,.right,l⟩
        obtain ⟨_,rfl,move⟩ := Routing.moved b h one
        exact nested (b := b) h (ir move)
    | collect | propagate =>
      obtain ⟨rfl,all⟩ := settled (fun _ => by rw [h]; simp) one
      exact all _ _ _

end ViveProofs.Concurrency.Interference.Full
