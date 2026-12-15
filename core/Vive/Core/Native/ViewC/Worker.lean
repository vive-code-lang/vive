-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.CallFrame
import Vive.C.Views.Worker.Parser
import Vive.Core.Native.ViewC.Public
import Vive.Core.Native.ViewC.Rules

namespace Vive.Core.Native.ViewC

def object : Ty → Option C.Views.Kind
  | .boolean => some .flag
  | .fp _ => some .word
  | .octet => some (.fixed IntDomain.octet.rep)
  | .integer t =>
    let r := t.storage.rep
    some (if r == IntDomain.word.rep || r == ⟨false,.u32⟩ then .word else .fixed r)
  | .named .. => some .aggregate
  | .ref .word => some .loan
  | ty => kind? ty

def types (args : List Slot) (decls : C.Views.Vars) :=
  args.map (object ∘ (·.ty)) = decls.map (fun v => some v.mode.kind)

instance : Decidable (types slots vars) := by unfold types; infer_instance

end Vive.Core.Native.ViewC
