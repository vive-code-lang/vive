-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Waiting.Network.Links

/-! The independent protocol libraries share a product store.
    Two enabled commands from different components commute. For
    commands in one component its own commutation law suffices. -/
namespace ViveProofs.Concurrency.Communication
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)

namespace Exchanges
open Vive.Language (Runtime)
open Waiting.Network (left right)

variable {a : Runtime X A C E G} {b : Runtime Y B K F W}

/-- If both commands can advance, executing them in either order
    returns the same local values, statuses and shared store. -/
def At (rt : Runtime X A C E G) (o v : A) (e : E) (i j : X) (g : G) :=
  ∀ {x y u z h k}, rt.prim o i g e = some (.next x u h) → rt.prim v j g e = some (.next y z k) →
    ∃ t, rt.prim v j h e = some (.next y z t) ∧ rt.prim o i k e = some (.next x u t)

theorem At.symm (h : At a o v e i j g) : At a v o e j i g := by
  intro x y u z n k r l
  obtain ⟨t,p,q⟩ := h l r
  exact ⟨t,q,p⟩

private theorem leftStep :
    (Vive.Link.runtime a b).prim (.inl op) x g e = some (.next ok y h) ↔
      ∃ i j, a.prim op x.1 g.1 e.1 = some (.next ok i j) ∧ y = (i,x.2) ∧ h = (j,g.2) := by
  constructor
  · intro one
    obtain ⟨raw,stay,keep⟩ := left one
    exact ⟨_,_,raw,Prod.ext rfl stay,Prod.ext rfl keep⟩
  · rintro ⟨_,_,raw,rfl,rfl⟩
    simp [Vive.Link.runtime,raw]; rfl

private theorem rightStep :
    (Vive.Link.runtime a b).prim (.inr op) x g e = some (.next ok y h) ↔
      ∃ i j, b.prim op x.2 g.2 e.2 = some (.next ok i j) ∧ y = (x.1,i) ∧ h = (g.1,j) := by
  constructor
  · intro one
    obtain ⟨raw,stay,keep⟩ := right one
    exact ⟨_,_,raw,Prod.ext stay rfl,Prod.ext keep rfl⟩
  · rintro ⟨_,_,raw,rfl,rfl⟩
    simp [Vive.Link.runtime,raw]; rfl

theorem separate : At (Vive.Link.runtime a b) (.inl o) (.inr v) e i j g := by
  intro x y u z h k s t
  obtain ⟨_,l,one,rfl,rfl⟩ := leftStep.mp s
  obtain ⟨_,r,two,rfl,rfl⟩ := rightStep.mp t
  exact ⟨(l,r),rightStep.mpr ⟨_,r,two,rfl,rfl⟩,leftStep.mpr ⟨_,l,one,rfl,rfl⟩⟩

theorem At.left (ok : At a o v e.1 i.1 j.1 g.1) : At (Vive.Link.runtime a b) (.inl o) (.inl v) e i j g := by
  intro x y u z h k s t
  obtain ⟨_,_,one,rfl,rfl⟩ := leftStep.mp s
  obtain ⟨_,_,two,rfl,rfl⟩ := leftStep.mp t
  obtain ⟨last,after,before⟩ := ok one two
  exact ⟨(last,g.2),leftStep.mpr ⟨_,last,after,rfl,rfl⟩,leftStep.mpr ⟨_,last,before,rfl,rfl⟩⟩

theorem At.right (ok : At b o v e.2 i.2 j.2 g.2) : At (Vive.Link.runtime a b) (.inr o) (.inr v) e i j g := by
  intro x y u z h k s t
  obtain ⟨_,_,one,rfl,rfl⟩ := rightStep.mp s
  obtain ⟨_,_,two,rfl,rfl⟩ := rightStep.mp t
  obtain ⟨last,after,before⟩ := ok one two
  exact ⟨(g.1,last),rightStep.mpr ⟨_,last,after,rfl,rfl⟩,rightStep.mpr ⟨_,last,before,rfl,rfl⟩⟩


private def next (rt : Runtime X A C E G) (op : A) (x : X) (g : G) (e : E) :=
  match rt.prim op x g e with
  | some (.next b y h) => some (b,y,h)
  | _ => none

private theorem next_iff : next a op x g e = some (tag,y,h) ↔ a.prim op x g e = some (.next tag y h) := by
  cases step : a.prim op x g e <;> simp only [next,step]
  · simp
  rename_i out
  cases out <;> simp

/-- Decide the square at a known store and pair of local permissions. -/
def check [DecidableEq X] [DecidableEq G] (a : Runtime X A C E G) (o v : A) (e : E) (i j : X) (g : G) :=
  match next a o i g e,next a v j g e with
  | some (x,u,h),some (y,z,k) =>
    match next a v j h e with
    | some (r,t,n) => decide ((r,t) = (y,z) ∧ next a o i k e = some (x,u,n))
    | none => false
  | _,_ => true

theorem checked [DecidableEq X] [DecidableEq G] (ok : check a o v e i j g) : At a o v e i j g := by
  intro x y u z h k s t
  simp only [check,next_iff.mpr s,next_iff.mpr t] at ok
  cases ran : next a v j h e <;> simp only [ran] at ok
  · contradiction
  rename_i triple
  obtain ⟨b,d,r⟩ := triple
  obtain ⟨eq,out⟩ := of_decide_eq_true ok
  cases eq
  exact ⟨r,next_iff.mp ran,next_iff.mp out⟩

end Exchanges
end ViveProofs.Concurrency.Communication
