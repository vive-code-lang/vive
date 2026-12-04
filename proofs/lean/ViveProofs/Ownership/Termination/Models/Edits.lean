-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Catalog
import ViveProofs.Libraries.Authored.Catalog.Vector

/-!
# Retained receivers in raw vector edits

The existing library catalog projects the public word vector
model to each selected supplier. Both outcomes retain the
first resulting slot. Its encoding carries the vector-validity
fact back into the lexical invocation after a pop.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Library.WordVector
open Library.Adapter (Layout)
open ViveProofs.Libraries.Authored (Catalog.scalar)

namespace Pop

def layout := ViveProofs.Libraries.Authored.Catalog.scalar 1 true
def io : Interface := ⟨[.vec,.vacant],fun b => if b then [.vec,.word] else [.vec]⟩

private theorem post (r : Request) :
    ∃ data, Library.Prefix (encoded (io.post (layout.spec Edit.Operation.pop.spec r).ok) data)
      (layout.spec Edit.Operation.pop.spec r).out := by
  unfold Library.Adapter.Layout.spec Function.comp Edit.Operation.spec Edit.Operation.owner Edit.Operation.value
  cases Edit.Operation.pop.ok r
  · exact ⟨(⟨_,r.valid⟩,()),rfl⟩
  · exact ⟨(⟨_,r.valid.pop⟩,r.vec.back,()),rfl⟩

private theorem covered : Covered io (layout.spec Edit.Operation.pop.spec) := by
  rintro ⟨⟨v,h⟩,_,_⟩ policy mem
  let r : Request := ⟨v,h,0,0,policy,mem⟩
  exact ⟨r,rfl,rfl,rfl,post _⟩

def entry := fromCatalog io (spec := layout.spec Edit.Operation.pop.spec)
  (fun g q => (Edit.cases_ g .pop).project? layout q) covered

end Pop

end ViveProofs.Ownership.Termination.Models
