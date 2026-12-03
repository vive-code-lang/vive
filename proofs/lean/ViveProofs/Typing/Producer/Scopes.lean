-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Variadic
import ViveProofs.Typing.Producer.Returns

/-! Synchronization of the mutable and ordinary loan indices with
    the public declaration at a formed source context. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open Check.Flow (Inspection held Configured)
open Check.Flow.AccessFacts (Reuse)

private theorem at_ (g : Env) (hi : i < g.slots.size) : g.slots[i] = g.slot i := by
  simp [Env.slot,hi]

private theorem local_ (declared : Configured c) (hi : i < c.slots.size) : c.slots[i] = c.scope.slot i := by
  have look : c.scope.slot i = c.slots[i]! := by
    obtain ⟨_,_,_,_,_,rfl⟩ := declared
    rfl
  rw [look,getElem!_pos c.slots i hi]

private theorem scalar {s : Slot} (v : s.ty.isScalar) : s.canForget := by
  unfold Slot.canForget
  cases h : s.ty <;> rw [h] at v <;> first | contradiction | exact Bool.or_eq_true_iff.mpr (.inr rfl)

private theorem enabled (formed : Configured c) (disabled : c.loanStates = false) (hi : i < c.slots.size) :
    c.slots[i]!.canForget := by
  have no : c.slots.any (fun s => !s.ty.isScalar) = false := by
    obtain ⟨_,_,_,_,_,rfl⟩ := formed
    exact disabled
  have valid := Array.any_eq_false.mp no i hi
  apply scalar
  simpa [getElem!_pos c.slots i hi] using valid

/-- When the compiler elides loan tracking, every slot is scalar.
    A formed value in such a slot carries no parent. -/
theorem legal_holders (cfg : Configured c) (ok : Check.MergeableFrame c.slots f) :
    held c f = SlotState.hasLoan f := by
  cases tracking : c.loanStates <;> simp only [held,tracking,Bool.false_eq_true,↓reduceIte]
  funext i
  symm
  apply Array.any_eq_false.mpr
  intro j hi
  have bound : j < c.slots.size := ok.1 ▸ hi
  have no := ((ok.2 j bound).forget (enabled cfg tracking bound)).2
  rw [getElem!_pos f j hi] at no
  intro h
  have bad := (Check.PlaceLoans.retained _).mp h
  simp [no] at bad

theorem Issued.reuse (made : Issued q c t) (legal : Check.MergeableFrame (env p q.decl plan).slots f) :
    Reuse c.scope (env p q.decl plan) := by
  intro i hi can
  have have_ : ((env p q.decl plan).slot i).canForget := by
    rwa [←home_forget,made.home,home_forget]
  have valid := legal.2 i hi
  rw [getElem!_pos _ i hi,at_ _ hi] at valid
  exact (valid.forget have_).1

def WindowIndex (g : Env) := g.slots.any (fun s => s.ty.isExclusiveView) = false ∨
  g.slots.any (fun s => !s.live && s.ty.isExclusiveView) = true

instance : Decidable (WindowIndex g) := by unfold WindowIndex; infer_instance

private theorem not_scalar {ty : Ty} (h : ty.isExclusiveView) : !ty.isScalar := by
  cases ty <;> first | rfl | contradiction

theorem Issued.mutableIndex (made : Issued q c t) (tracking : WindowIndex (env p q.decl plan))
    (hi : i < (env p q.decl plan).slots.size) (lock : ((env p q.decl plan).ty i).isExclusiveView) :
    c.mutableWindows ∧ c.loanStates := by
  let g := env p q.decl plan
  have ready : g.slots.any (fun s => !s.live && s.ty.isExclusiveView) := by
    rcases tracking with no | ok
    · have bad := Array.any_eq_false.mp no i hi
      rw [at_ _ hi,show ((g.slot i).ty).isExclusiveView = true from lock] at bad
      contradiction
    exact ok
  obtain ⟨j,hj,fresh⟩ := Array.any_eq_true.mp ready
  have cfg := made.recorded.trace.configured
  have bound : j < c.slots.size := (made.aligned (p:=p) (plan:=plan)).width ▸ hj
  have raw : (!c.slots[j].live && c.slots[j].ty.isExclusiveView) := by
    rw [local_ cfg bound]
    rw [at_ _ hj] at fresh
    have eq := made.home (p:=p) (plan:=plan) j
    have same := congrArg (fun s : Slot => !s.live && s.ty.isExclusiveView) eq
    simp only [home_live,Admission.home_ty] at same
    rwa [←same]
  have nonScalar := not_scalar (Bool.and_eq_true_iff.mp raw).2
  obtain ⟨_,_,_,_,_,rfl⟩ := cfg
  exact ⟨Array.any_eq_true.mpr ⟨j,bound,raw⟩,Array.any_eq_true.mpr ⟨j,bound,nonScalar⟩⟩

def NoPlaces (g : Env) := g.slots.any (fun s => s.placeHome.isSome) = false

instance : Decidable (NoPlaces g) := by unfold NoPlaces; infer_instance

theorem NoPlaces.unplaced (flat : NoPlaces g) (i : Nat) : (g.slot i).placeHome = none := by
  unfold Env.slot
  by_cases hi : i < g.slots.size
  · have no := Array.any_eq_false.mp flat i hi
    simpa [hi] using no
  rw [getElem?_neg g.slots i hi]; rfl

theorem Issued.unplaced (made : Issued q c t) (flat : NoPlaces (env p q.decl plan)) :
    Check.Flow.AccessFacts.Unplaced c.scope := by
  intro i
  have place := congrArg (fun x : Slot => x.placeHome) (made.home (p:=p) (plan:=plan) i)
  simp only [home_place] at place
  rw [←place]
  exact flat.unplaced i

theorem Issued.separates (made : Issued q c t) (tracking : WindowIndex (env p q.decl plan))
    (flat : NoPlaces (env p q.decl plan)) (width : s.size = (env p q.decl plan).slots.size)
    (checked : Inspection c pc s op) : Separates (env p q.decl plan) s op := by
  refine ⟨?_,.inr (.inl (by simp only [show (env p q.decl plan).slots.any _ = false from flat,Bool.not_false]))⟩
  cases restoration : restoresOctets op
  case true => exact .inl rfl
  right
  rintro ⟨held,i⟩ mem exclusive pair input tested
  have found : s[i]? = some held := by simpa using List.mem_zipIdx_iff_getElem?.mp mem
  obtain ⟨hi,here⟩ := Array.getElem?_eq_some_iff.mp found
  obtain ⟨mutable_,indexed⟩ := made.mutableIndex tracking (width ▸ hi) exclusive
  have bound : i < c.slots.size := (width.trans (made.aligned (p:=p) (plan:=plan)).width) ▸ hi
  have raw : c.slots[i]!.ty.isExclusiveView := by
    rw [getElem!_pos _ i bound,local_ made.recorded.trace.configured bound,←made.ty (p:=p) (plan:=plan)]
    exact exclusive
  have no := checked.exclusive mutable_ indexed restoration i hi raw pair input tested
  rwa [getElem!_pos s i hi,here] at no

end ViveProofs.Typing.Producer
