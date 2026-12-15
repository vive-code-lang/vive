-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered
import Vive.Compiler.RenderedFloating.Workers
import Vive.Core.Native.FloatingC.Flow
import Vive.Core.Native.FloatingC.Group.Budget

/-!
# Relating a typed optimized numeric worker to its rendered definition

The chain uses the optimizer's proof of equivalence on completed
public observations and a mixed C certificate for the intermediate
worker. Parameter types and entry occupancy supply corresponding
inputs. The checked primitive list guarantees unique numerical
results for the C simulation, so the ordinary deterministic reference
used by the optimizer suffices. This includes conversion from an
integer and operations on transported raw bits.
-/

namespace Vive.Compiler.RenderedFloating

open Core
open Native.FloatingC.Flow (Issued)

def key (slot : Slot) := (slot.ty, slot.live)

abbrev SameParameters (a b : Proc) := a.args.map key = b.args.map key

structure Chain (source : Checked) (l : Native.Lowering) (root : String) where
  unit : C.TranslationUnit
  rendered : l.render = .ok unit
  steps : Rendered.Chain source l.graph root (l.toModule.symbol root) unit (fun q _ => Issued q l root)
  parameters : SameParameters steps.original.decl steps.image.proc.decl
  unique : steps.image.worker.singleResult

def inspect (p : Checked) (l : Native.Lowering) (root : String) (product := Workers.read l) :
    Result (Chain p l root) := do
  let ⟨⟨u,rendered⟩,bodies⟩ ← product
  let symbol := l.toModule.symbol root
  let some ⟨d,_⟩ := C.Scalar.Worker.locateIndexedWith bodies symbol
    | throw s!"'{root}' has no complete C definition in the mixed worker grammar"
  let t ← Rendered.composeWith p l.graph root symbol u
    (fun graph _ => Native.FloatingC.Flow.inspectDefinition graph l root u rendered d)
  if params : SameParameters t.original.decl t.image.proc.decl then
    if unique : t.image.worker.singleResult then return ⟨u, rendered, t, params, unique⟩
    else throw "optimized floating worker can choose among distinct quiet NaNs"
  else throw "optimized floating worker has different input types or occupancy"

namespace Group

open Native.FloatingC.Group (Image)

structure Issued (p : Checked) (l : Native.Lowering) (root : String) where
  unit : C.TranslationUnit
  rendered : l.render = .ok unit
  image : Image p root (l.toModule.symbol root) unit

def inspect (p : Checked) (l : Native.Lowering) (root : String) (product := Workers.read l) :
    Result (Issued p l root) := do
  let ⟨⟨u,h⟩,bodies⟩ ← product
  return ⟨u,h,← Native.FloatingC.Group.inspect p root (l.toModule.symbol root) u bodies⟩

/-- A repeated scalar input can arrive by pointer in its own C
    compound literal. The mixed worker model keeps each copy private. -/
def repeats (p : Checked) := p.procs.any fun q => q.code.any fun
  | .step (.call _ _ args []) .. => (duplicate? args).isSome
  | _ => false

def hasSlots (q : CheckedProc) := q.decl.slots.any (fun slot => slot.ty matches .fp _)

def usesFloating (p : Checked) (q : CheckedProc) :=
  hasSlots q || (p.procs.any hasSlots && (p.reachable q.decl.name).toOption.any (fun g => g.procs.any hasSlots))

end Group

end Vive.Compiler.RenderedFloating
