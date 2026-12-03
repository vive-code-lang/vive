-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordDeque.Declaration
import Vive.Core.Reference.Library.WordDeque.Window

/-! The checker registers the iterator as an anchored role of the exact
    nominal parent. Acquisition and step declarations retain the
    register mapping inside the imported library. -/
namespace ViveProofs.Libraries.WordDeque
variable {s : Supplied.Snapshot}
open Vive.Core Reference Library.WordDeque

def role := collection.qualified "Iter"
def registered (e : Entry s root) :=
  (e.source.types.residents[role]?).map (fun r => (r.parent,r.parentInput,r.carrier,r.kind == .anchored)) =
    some (collection.resource,0,Window.ty.spelling,true)

def association (e : Entry s root) (name : String) (producer : Bool) : Prop :=
  if producer then e.source.types.residentProducers[name]? = some role else
    (e.source.types.residentInputs[name]?).map (fun inputs => inputs.toList.map fun i => (i.parentInput,i.residentInput)) =
      some [(0,1)]

def anchored (name : String) (source : Contract) (producer : Bool) (e : Entry s root) :=
  let target := collection.qualified name
  collection.domains e ∧ registered e ∧ source.declared e target ∧ association e target producer ∧
    (producer = false → association e root false)

instance (name : String) (d : Contract) (prod : Bool) (e : Entry s root) :
    Decidable (anchored name d prod e) := by
  unfold anchored registered association; infer_instance

end ViveProofs.Libraries.WordDeque
