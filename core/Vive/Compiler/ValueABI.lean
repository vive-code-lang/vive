-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.HostEntry.Carrier
import Vive.Core.Reference.State

namespace Vive.Compiler.ValueABI
open Vive.Core Reference

abbrev Words := Nat → UInt64

def words (xs : List UInt64) : Words := fun i => xs[i]!

/-- By-value words precede the result slots. Wrappers discarding the
    whole refusal frame only read their result slots on success. -/
def WordFrame (d : Proc) (n k : Nat) (vacantOnRefusal := true) : Prop :=
  d.args.length = n+k ∧ ∀ x ∈ d.args.zipIdx, (x.1.ty matches .word) = true ∧
    x.1.live = decide (x.2 < n) ∧ x.1.hostEdit = false ∧
    (n ≤ x.2 → d.liveOnExit true x.1 ∧ (if vacantOnRefusal then d.liveOnExit false x.1 = false else True))

instance : Decidable (WordFrame d n k vacantOnRefusal) := by unfold WordFrame; infer_instance

def entryArgs (n size : Nat) (w : Words) : Slots :=
  Array.ofFn fun i : Fin size => if i.val < n then some (.word (w i)) else none

end Vive.Compiler.ValueABI
