-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Workers
import ViveProofs.Renderer.Floating.Emission

/-!
# Physical objects of a floating worker

`Objects` relates every initialized raw or word slot to its declared
C object, and provides writable storage at each declared position.
Different logical positions have distinct addresses. The relation
holds for the call's parameter values and uninitialized automatic
storage. A permitted write preserves the physical layout and the raw
representation, including the selected payload of a NaN.
-/

namespace ViveProofs.Renderer.Floating

open Vive.Core Native
open Vive.C.Scalar (Variable Store Address Number put)
open Vive.C.Floating (Worker)
open Reference.FrameOccupancy.Composition (scalarPlace)
open Native.FloatingC (resultType)
open FloatingC.Workers (layout Signature storage)

variable {w : Worker} {addr : Address} {store : Store}

def Allocated (w : Worker) (addr : Address) (s : Store) :=
  ∀ (i : Nat) v, w.vars[i]? = some v →
    ∃ cell, s (addr v.place) = some cell ∧ cell.ty = v.ty ∧ cell.writable

structure Objects (w : Worker) (addr : Address) (store : Store) (slots : Reference.Slots) : Prop where
  separate : ∀ i, Separate (layout w) addr i
  allocated : Allocated w addr store
  values : Represents (layout w) addr store slots

/-- The result is well-shaped for the next Core instruction and has
    exactly the carrier checked at the physical C destination. -/
theorem produced (input : Arithmetic.Floating.Inputs slots op pred) (allow : pred.permitted (some v)) :
    (scalarPlace rs row op).Holds rs args (some v) ∧
      ∃ n, representation v = some n ∧ resultType op = some n.ty := by
  cases input
  case fromBits i w p _ =>
    change some v = Arithmetic.Floating.fromBits p w at allow
    unfold Arithmetic.Floating.fromBits at allow
    split at allow <;> cases allow
    exact ⟨⟨_, rfl, .fp⟩, _, rfl, rfl⟩
  case bits =>
    cases allow
    exact ⟨⟨_, rfl, .word⟩, _, rfl, rfl⟩
  case neg =>
    cases allow
    exact ⟨⟨_, rfl, .fp⟩, _, rfl, rfl⟩
  all_goals
    obtain ⟨_, same, _⟩ := allow
    cases same
    exact ⟨⟨_, rfl, .fp⟩, _, rfl, rfl⟩

theorem home (decl : w.vars[d]? = some x) : (layout w).place d = some x.place := by
  simp [layout, decl]

theorem Objects.ready (objects : Objects w addr store slots) (decl : w.vars[d]? = some x)
    (typed : resultType op = some x.ty) : Ready (layout w) addr store d op := by
  obtain ⟨cell, found, ty, writable⟩ := objects.allocated d x decl
  exact ⟨_, typed, _, cell, home decl, found, ty, writable⟩

theorem Objects.install (objects : Objects w addr store slots) (decl : w.vars[d]? = some x)
    (inside : d < slots.size) (type_ : x.ty = n.ty) (repr : representation v = some n) :
    Objects w addr (install addr store x.place (some v)) (Arithmetic.Floating.write slots d (some v)) := by
  have target := home decl
  refine ⟨objects.separate, ?_, objects.values.install inside target (objects.separate d) _⟩
  intro i y loc
  by_cases same : d = i
  · subst i
    cases Option.some.inj (decl.symm.trans loc)
    exact ⟨⟨n.ty, some n.val, true⟩, by simp [Floating.install, repr, put], type_.symm, rfl⟩
  · rw [install_other (objects.separate d i _ _ target (home loc) same)]
    exact objects.allocated i y loc

end ViveProofs.Renderer.Floating
