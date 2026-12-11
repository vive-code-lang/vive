-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Range.Restoration
import Vive.Core.ReferenceFacts
import Vive.Core.Reference.Provider.ABI
import Vive.Core.Reference.Preparation

namespace Vive.Core.Reference.Provider

/-- If the actual is repeated, its last formal determines its value.
    Unique ownership arguments have exactly one such position. -/
theorem resume_at (f : Machine.Frame) (args : List Nat) (parents : List (Nat × ByteView))
    (yes no : Nat) (out : Effect) {i j : Nat} (atArg : args[j]? = some i)
    (last : i ∉ args.drop (j+1)) (bound : i < f.slots.size) :
    (resume f args parents yes no out).slots[i]? = some (restoreParents parents out.slots)[j]! := by
  change (restoreArgs (moveArgs f.slots args) args (restoreParents parents out.slots))[i]? = _
  rw [Range.restore_moved,Range.restore_at ⟨atArg,last⟩ bound]

theorem resume_unpassed (f : Machine.Frame) (args : List Nat) (parents : List (Nat × ByteView))
    (yes no : Nat) (out : Effect) (away : i ∉ args) :
    (resume f args parents yes no out).slots[i]? = f.slots[i]? :=
  Range.call_other _ _ _ _ away

/-- Even a narrowed noescape argument resumes with the original parent
    descriptor. This applies to either ordinary status. -/
theorem resume_retained {f : Machine.Frame} {args : List Nat} {i j : Nat} {out : Effect}
    (prepared : prepareCall f.slots args windows = .ok (some (actual,parents)))
    (atArg : args[j]? = some i) (last : i ∉ args.drop (j+1)) (bound : i < f.slots.size)
    (inside : j < out.slots.size) (same : out.slots[j]! = actual[j]!) :
    (resume f args parents yes no out).slots[i]? = f.slots[i]? := by
  rw [resume_at _ _ _ _ _ _ atArg last bound,restore_retained prepared atArg inside (fun _ => same)]
  rw [getElem?_pos f.slots i bound,getElem!_pos f.slots i bound]

/-- Whole returns include fresh outputs and transferred owners. The
    provider supplies no extra writes into the suspended caller. -/
theorem resume_whole {f : Machine.Frame} {args : List Nat} {i j : Nat}
    (prepared : prepareCall f.slots args windows = .ok (some (actual,parents)))
    (atArg : args[j]? = some i) (last : i ∉ args.drop (j+1)) (bound : i < f.slots.size)
    (whole : ∀ w ∈ windows, w.position ≠ j) :
    (resume f args parents yes no out).slots[i]? = some out.slots[j]! := by
  rw [resume_at _ _ _ _ _ _ atArg last bound,restore_plain_value prepared whole]

end Vive.Core.Reference.Provider
