-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Reader

/-! A loop invariant can leave private slots unspecified. Each saved
    slot carries its exact value or vacancy from the previous frame.
    Reads of scalar or resource values still require a known symbol. -/
namespace Vive.Core.Reference.Library.Adapter
variable {W V : Type}

def Env.withSaved (e : Env W V) (s : Slots) := {e with saved := s}

def Template.privateSlots (n : Nat) : Template W V := ((List.range n).map Symbol.saved).toArray
def savedSlots (n : Nat) (s : Slots) := ((List.range n).map fun i => s[i]!).toArray

theorem Env.privateSlots (e : Env W V) : e.slots (.privateSlots n) = savedSlots n e.saved := by
  simp [slots,Template.privateSlots,savedSlots,List.map_map,Function.comp_def,Env.value]

def Symbol.restore (actual : Template W V) : Symbol W V → Symbol W V
  | .saved i => actual[i]!
  | s => s

def Template.overlay (actual expected : Template W V) := expected.map (Symbol.restore actual)

theorem Env.overlay (e : Env W V) (actual expected : Template W V) :
    e.slots (Template.overlay actual expected) = (e.withSaved (e.slots actual)).slots expected := by
  have eq : e.value ∘ Symbol.restore actual = (e.withSaved (e.slots actual)).value := by
    funext sym
    cases sym <;> first | rfl | exact (e.read actual _).symm
  unfold Template.overlay
  change Array.map _ (Array.map _ _) = Array.map _ _
  rw [Array.map_map,eq]

theorem Env.agrees (e : Env W V) (h : Template.overlay actual expected = actual) :
    e.slots actual = (e.withSaved (e.slots actual)).slots expected := by
  rw [←overlay,h]

end Vive.Core.Reference.Library.Adapter
