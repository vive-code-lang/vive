-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Context

/-! A callback contract describes the slots visible to its caller.
    A returned slot may be vacant, retain an input, or supply a new
    value. A retained handle preserves its actual identity. -/
namespace Vive.Core.Reference.Library.Dialogue

open Adapter (Template)

inductive Output
  | vacant
  | keep (source : Nat)
  | word
  | value
  deriving DecidableEq, Repr

abbrev Layout := Array Output

def Output.matches (args : Slots) (actual : Option Value) : Output → Prop
  | .vacant => actual = none
  | .keep i => actual = args[i]!
  | .word => ∃ w, actual = some (.word w)
  | .value => ∃ v, actual = some v

/-- Only the argument positions returned to the caller are observed. -/
def Layout.holds (layout : Layout) (args out : Slots) :=
  ∀ (i : Nat) (h : i < layout.size), layout[i].matches args out[i]!

def Output.template (args : Cells) (i : Nat) : Output → Cell
  | .vacant => .vacant
  | .keep j => args[j]!
  | .word => wordAt 0 i
  | .value => itemAt 0 i

def Layout.template (layout : Layout) (args : Cells) : Cells :=
  Array.ofFn fun i : Fin layout.size => layout[i.val].template args i.val

structure Replies where
  yes : Layout
  no : Layout
  deriving DecidableEq, Repr

def Replies.on (spec : Replies) (ok : Bool) := if ok then spec.yes else spec.no

def Replies.covers (spec : Replies) (len : Nat) := spec.yes.size = len ∧ spec.no.size = len
instance : Decidable (Replies.covers spec n) := by unfold Replies.covers; infer_instance

/-- Both replies refer to the same caller and actuals, shifted once to
    make room for the arriving values at level zero. -/
structure ReplyFrame where
  caller : Cells
  positions : List Nat
  inputs : Cells

def ReplyFrame.prepare (s : Cells) (args : List Nat) : ReplyFrame :=
  let caller : Cells := shifted s
  ⟨caller,args,caller.gather args⟩

def ReplyFrame.receive (f : ReplyFrame) (layout : Layout) : Cells :=
  f.caller.restore f.positions (layout.template f.inputs)

def Layout.restore (layout : Layout) (s : Cells) (args : List Nat) : Cells :=
  (ReplyFrame.prepare s args).receive layout

private theorem fill {s : Cells} {k : Output} {e : Env} {out : Slots}
    (h : k.matches ((e.bind out m).slots s) out[i]!) :
    (world (e.bind out m)).value (k.template s i) = out[i]! := by
  cases k with
  | vacant => exact h.symm
  | keep j => rw [Output.template,← Adapter.Env.read]; exact h.symm
  | word => obtain ⟨w,hw⟩ := h; exact (answer_word hw).trans hw.symm
  | value => obtain ⟨v,hv⟩ := h; exact (answer_item hv).trans hv.symm

theorem Layout.read {s : Cells} {layout : Layout} {e : Env}
    (h : layout.holds ((e.bind out m).slots s) out) (i : Nat) (bound : i < layout.size) :
    out[i]! = ((e.bind out m).slots (layout.template s))[i]! := by
  rw [Adapter.Env.read]
  have hi : i < (layout.template s).size := by simp [template,bound]
  rw [getElem!_pos (layout.template s) i hi]
  simp only [template,Array.getElem_ofFn]
  exact (fill (h i bound)).symm

theorem Layout.restored {args : List Nat} {s : Cells} {layout : Layout} {e : Env}
    (size : layout.size = args.length) (h : layout.holds (e.slots (s.gather args)) out) :
    (e.bind out m).slots (layout.restore s args) = restoreArgs (moveArgs (e.slots s) args) args out := by
  have inputs : (e.bind out m).slots (Template.gather (shifted s) args) = e.slots (s.gather args) := by
    simp only [Env.slots, Adapter.Env.args]
    rw [show (world (e.bind out m)).slots (shifted s) = (world e).slots s from e.shifted s]
  rw [←inputs] at h
  apply Eq.trans (b := restoreArgs (moveArgs ((e.bind out m).slots (shifted s)) args) args out)
  · exact Adapter.Env.restore_slots (world (e.bind out m)) _ _ _ (fun k inside => read h k (size ▸ inside))
  · rw [Env.shifted]

def Replies.uniform (row : Layout) : Replies := ⟨row,row⟩

@[simp] theorem Replies.on_uniform (row : Layout) (b : Bool) : (Replies.uniform row).on b = row := by
  cases b <;> rfl

end Vive.Core.Reference.Library.Dialogue
