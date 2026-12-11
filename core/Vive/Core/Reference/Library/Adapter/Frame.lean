-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Reader

/-! A loop invariant can leave private slots unspecified. Each saved
    slot carries its exact value or vacancy from the previous frame.
    Reads of scalar or resource values still require a known symbol. -/
namespace Vive.Core.Reference.Library.Adapter
variable {W V : Type}

def Env.withSaved (e : Env W V) (s : Slots) := {e with saved := s}

def Template.privateSlots (n : Nat) : Template W V := Array.ofFn fun i : Fin n => .saved i
def savedSlots (n : Nat) (s : Slots) := Array.ofFn fun i : Fin n => s[i.val]!

theorem Env.privateSlots (e : Env W V) : e.slots (.privateSlots n) = savedSlots n e.saved := by
  ext i <;> simp [slots,Template.privateSlots,savedSlots,value]

def Symbol.restore (actual : Template W V) : Symbol W V → Symbol W V
  | .saved i => actual[i]!
  | s => s

def Template.overlay (actual expected : Template W V) := expected.map (Symbol.restore actual)

/-- A loop invariant describes the current frame after restoring its saved slots. -/
def Template.Agrees (actual expected : Template W V) := Template.overlay actual expected = actual

/-- Restore each slot as it is compared, without constructing a second frame. -/
instance [DecidableEq W] [DecidableEq V] (actual expected : Template W V) :
    Decidable (Template.Agrees actual expected) :=
  decidable_of_iff (expected.isEqv actual (fun s v => s.restore actual == v) = true) (by
    rw [Template.Agrees,Template.overlay,←Array.isEqv_eq]
    simp only [Array.isEqv_iff_rel,Array.size_map,Array.getElem_map])

theorem Env.overlay (e : Env W V) (actual expected : Template W V) :
    e.slots (Template.overlay actual expected) = (e.withSaved (e.slots actual)).slots expected := by
  have eq : e.value ∘ Symbol.restore actual = (e.withSaved (e.slots actual)).value := by
    funext sym
    cases sym <;> first | rfl | exact (e.read actual _).symm
  unfold Template.overlay
  change Array.map _ (Array.map _ _) = Array.map _ _
  rw [Array.map_map,eq]

theorem Env.agrees (e : Env W V) (h : Template.Agrees actual expected) :
    e.slots actual = (e.withSaved (e.slots actual)).slots expected := by
  unfold Template.Agrees at h
  rw [←overlay,h]

end Vive.Core.Reference.Library.Adapter
