-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Collection
import Vive.Core.Reference.Library.WordSet.Model

/-! The nominal set owner, finalizer and scalar domains. -/
namespace ViveProofs.Libraries.WordSet
open Vive.Core Reference Library.WordSet
variable {s : Supplied.Snapshot}

def collection : Collection := ⟨"std.hashset","Set"⟩
def named := collection.named
def domains (e : Entry s root) :=
  collection.domains e ∧ e.interval (named "Key")=some (0,2^64-1) ∧
  e.interval (named "Found")=some (0,1) ∧ e.interval (named "Inserted")=some (0,1)
instance (e : Entry s root) : Decidable (domains e) := by unfold domains; infer_instance

end ViveProofs.Libraries.WordSet
