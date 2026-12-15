-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.History
import Vive.Core.Optimize.Variants.Typed
import Vive.Core.Reference.Typing.Active

namespace ViveProofs.Renderer.Views.Group
open Vive.Core Reference Native.ViewC.Group
open FrameOccupancy.Composition (ValuesAt ValuePath)
variable {p : Checked} {q : CheckedProc} {notes : Typing.Notes} {start initial : Slots} {op : Op}

theorem seen (state : Typed.Active p root notes policy q initial pc slots) :
    ValuesAt p.records q.decl slots := by
  intro i v read
  have hit := FrameOccupancy.Composition.source_slot read
  have shape := (state.physical.slot i).typed v hit
  simpa [Check.slotAt_eq,Typing.env,Typing.Env.ty,Typing.Env.slot,getElem!_def] using shape

/-- Keep the actual type of each reached frame for omitted case tests. -/
structure Trace (p : Checked) (root : String) (notes : Typing.Notes) (policy : RunPolicy)
    (q : CheckedProc) (start : Slots) (pc : Nat) (s : Slots) : Prop where
  typed : Typed.Active p root notes policy q start pc s
  history : StagedPath p policy q start pc s
  values : ValuePath p.records q start pc s

theorem Trace.begin_ (state : Typed.Active p root notes policy q s 0 s) :
    Trace p root notes policy q s 0 s :=
  ⟨state,.entry,.start (seen state)⟩

variable (path : Trace p root notes policy q start pc s)
include path

theorem Trace.advance (state : Typed.Active p root notes policy q start dst t)
    (hist : StagedPath p policy q start dst t) (step_ : RawStep q policy pc s dst t) :
    Trace p root notes policy q start dst t :=
  ⟨state,hist,path.values.step step_ (seen state)⟩

theorem Trace.primitive (site : q.code[pc]? = some (.step op y n))
    (ran : runOp policy s m op = .ok out)
    (state : Typed.Active p root notes policy q start (if out.ok then y else n) out.slots) :
    Trace p root notes policy q start (if out.ok then y else n) out.slots :=
  path.advance state (.op path.history site ran) (.op site ran)

theorem Trace.fixed (site : q.code[pc]? = some (.step (.caseOf i tag xs false) y n))
    (ran : runOp policy s m (.caseOf i tag xs false) = .ok out)
    (known : (Optimizer.Variants.decisions p.records q)[pc]?.join = some take) : out.ok = take :=
  Optimizer.Variants.path_case path.values known site ran
end ViveProofs.Renderer.Views.Group
