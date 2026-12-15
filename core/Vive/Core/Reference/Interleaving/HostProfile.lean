-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Foreign.Profile
import Vive.Core.Reference.Interleaving.Instructions
import Vive.Core.Reference.Provider.Direct
import Vive.Core.Reference.Provider.Memory

/-! Code and provider admission for hosted workers. -/
namespace Vive.Core.Reference.Interleaving.Hosted

/-- A waiting primitive returns the next host state with no exit effect. -/
abbrev Driver (σ : Type) := Proc → Slots → Memory → σ → Result (Option Effect × σ)

def ordinary : Instr → Bool
  | .fault | .step (.bank ..) .. | .step (.protocol ..) .. |
    .step .choice .. | .step .joinStart .. => false
  | _ => true

def Routed (d : Proc) (positions : List Nat) (windows : List CallWindow) : Prop :=
  positions.length = d.args.length ∧ Provider.ByteEdits d windows ∧ ∀ i : Fin d.args.length,
    (d.args[i].ty matches .buf _) → positions.count positions[i.val]! = 1 ∧ ∀ w ∈ windows, w.position ≠ i.val

instance (d xs ws) : Decidable (Routed d xs ws) := by
  let slots := d.args.toArray
  have arg (i : Fin d.args.length) : d.args[i] = slots[i.val]'(by simp [slots]) := by simp [slots]
  unfold Routed
  simp only [arg]
  infer_instance

def Links (p : Checked) (names : List String) (caller : Proc) : Instr → Bool
  | .step (.call name _ xs ws) .. =>
    let width := caller.slots.length
    names.contains name && xs.all (· < width) &&
      (p.findProc? name).any (fun q => !q.decl.nativeLeaf.isSome || decide (Routed q.decl xs ws))
  | _ => true

def supported (p : Checked) (names : List String) (q : CheckedProc) (pc : Nat) (unwind : Bool := false) : Bool :=
  let ins := q.code[pc]!
  Schedule.bounds q.code.size ins && Links p names q.decl ins &&
    (ordinary ins || special ins || (unwind && (ins matches .fault)))

def Admitted (p : Checked) (names : List String) (q : CheckedProc) (unwind : Bool := false) : Prop :=
  (q.decl.nativeLeaf.isSome = true → Provider.direct q.decl = true ∧ q.decl.callback.isNone = true ∧
    (Foreign.checkShape q.decl p.records).isOk = true) ∧
  (q.decl.nativeLeaf.isSome = false → q.code.size > 0) ∧ ∀ i : Fin q.code.size, supported p names q i.val unwind

instance (p names q mode) : Decidable (Admitted p names q mode) := by unfold Admitted; infer_instance

def Control (p : Checked) (names : List String) (unwind : Bool := false) : Prop :=
  ∀ name ∈ names, (p.findProc? name).any (fun q => decide (Admitted p names q unwind)) = true

instance (p names mode) : Decidable (Control p names mode) := by unfold Control; infer_instance

def Registered (p : Checked) (names : List String) (q : CheckedProc) :=
  ∃ name ∈ names, p.findProc? name = some q

end Vive.Core.Reference.Interleaving.Hosted
