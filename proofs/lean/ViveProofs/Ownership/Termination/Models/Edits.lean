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
def io : Interface := ⟨[.vec,.vacant],fun _ => [.vec]⟩

private def held (r : Request) := if Edit.Operation.pop.ok r then r.vec.pop else r.vec

private theorem valid (r : Request) : (held r).Valid := by
  unfold held
  split
  · exact r.valid.pop
  · exact r.valid

private theorem owner (r : Request) : (Edit.Operation.pop.spec r).out[0]! = some (held r).owner := by
  unfold Edit.Operation.spec Edit.Operation.owner held
  cases Edit.Operation.pop.ok r <;> rfl

private theorem covered : Covered io (layout.spec Edit.Operation.pop.spec) := by
  rintro ⟨⟨v,h⟩,_,_⟩ policy mem
  let r : Request := ⟨v,h,0,0,policy,mem⟩
  refine ⟨r,rfl,rfl,rfl,(⟨held r,valid r⟩,()),?_⟩
  have first := Keeps.prefix_ (l := layout) ⟨rfl,rfl⟩ (Edit.Operation.pop.spec r)
  rw [owner] at first
  exact first

def entry := fromCatalog io (spec := layout.spec Edit.Operation.pop.spec)
  (fun g q => (Edit.cases_ g .pop).project? layout q) covered

end Pop

end ViveProofs.Ownership.Termination.Models
