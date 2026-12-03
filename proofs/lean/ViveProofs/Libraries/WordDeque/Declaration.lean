-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Collection
import Vive.Core.Reference.Library.WordDeque.Model

/-! The nominal word-deque resource and its public domains. -/
namespace ViveProofs.Libraries.WordDeque
variable {s : Supplied.Snapshot}
open Vive.Core Reference Library.WordDeque

def collection : Collection := ⟨"std.deque","Deque"⟩
def named := collection.named

def finalized (carrier : String × String) (e : Entry s root) :=
  let name := collection.qualified carrier.1
  collection.domains e ∧ (e.source.types.resources[name]? = some (some carrier.2) ∨
    e.source.types.resources[name]? = some (some (collection.qualified carrier.2)))

instance (d : String × String) (e : Entry s root) : Decidable (finalized d e) := by unfold finalized; infer_instance

def dequeOwner := ("Deque","release")
def drainOwner := ("Drain","release_drain")
def intoOwner := ("IntoIter","release_into")

end ViveProofs.Libraries.WordDeque
