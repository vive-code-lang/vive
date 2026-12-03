-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Frame
import Vive.Core.Reference.Typing.Preservation

/-!
# Physical input slots at a reached numerical instruction

The active-frame invariant from reference execution supplies the
same typed slot evidence used by the numerical proofs, including at
a called procedure. `AtPhysicalFrame.of_prefix` accepts a concrete
provider prefix and the generic typed-activation premises. The
primitive preservation premise follows from `Typed.preservation`
under its declared record and storage conditions.
-/

namespace ViveProofs.Arithmetic
open Vive.Core Vive.Core.Reference

abbrev AtPhysicalFrame := AtFrame Typed.Realizes

theorem AtPhysicalFrame.of_active (typed : Typing.WellTyped p root notes)
    (active : Typed.Active p root notes policy f.proc input f.pc f.slots) :
    AtPhysicalFrame p root notes f :=
  ⟨active.position.reached, _, (Typed.site typed active.position.reached).1, active.physical⟩

theorem AtPhysicalFrame.of_prefix (typed : Typing.WellTyped p root notes)
    (dispatch : Typed.Dispatch p root notes policy) (concrete : Typed.Instantiated p root notes)
    (preserves : Typed.Preservation p root notes)
    (lookup : p.findProc? root = some q) (inputs : FrameOccupancy.Composition.Inputs p.records q.decl args)
    (host : Provider.Supplies p oracle (Typed.Reply p.records))
    (run : Provider.Prefix p policy oracle q args m initial f stack mem state) :
    AtPhysicalFrame p root notes f := by
  obtain ⟨_, act⟩ := Typed.prefix_active typed dispatch concrete preserves lookup inputs host run
  exact .of_active typed act

theorem AtPhysicalFrame.of_reachable (typed : Typing.WellTyped p root notes)
    (dispatch : Typed.Dispatch p root notes policy) (concrete : Typed.Instantiated p root notes)
    (preserves : Typed.Preservation p root notes)
    (lookup : p.findProc? root = some q) (inputs : FrameOccupancy.Composition.Inputs p.records q.decl args)
    (run : Reference.Reachable p policy q args m f.proc f.pc f.slots) :
    AtPhysicalFrame p root notes f := by
  obtain ⟨_, _, observed⟩ := Provider.Prefix.of_reachable (oracle := Provider.closed) (host := ()) run
  exact .of_prefix typed dispatch concrete preserves lookup inputs (Provider.closed_supplies _ _) observed

end ViveProofs.Arithmetic
