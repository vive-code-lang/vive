-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Rehash

/-!
# Pair removal and scalar observations of a map

Both forms of pair removal restore a valid receiver.
The length, capacity and emptiness observations supply a
word that can be used in a later reservation request.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Library.Adapter (Layout)
open ViveProofs.Libraries.Authored.Catalog (scalar)

namespace Mapping
open Library.WordMap

namespace Measure

def layout := scalar 1 true
def io : Interface := ⟨[.viewMap,.vacant],fun _ => [.viewMap,.word]⟩

private theorem covered (q : Query) (reads : q ∈ [Query.len,.capacity,.isEmpty]) : Covered io (layout.spec (Inspect.spec q)) := by
  rintro ⟨⟨v,h⟩,_,_⟩ policy mem
  let result : UInt64 := (q.answer v 0).getD 0
  simp only [List.mem_cons,List.not_mem_nil,or_false] at reads
  rcases reads with rfl | rfl | rfl <;>
    exact ⟨⟨v,h,0,policy,mem⟩,rfl,rfl,rfl,(⟨v,h⟩,result,()),rfl⟩

def entry (q : Query) (ok : q ∈ [Query.len,.capacity,.isEmpty]) :=
  fromCatalog io (spec := layout.spec (Inspect.spec q))
    (fun g t => (Inspect.paths g q).project? layout t) (covered q ok)
end Measure

def methods := entries ++ [Removal.entry true true,Removal.entry false true,Measure.entry .len (by simp),
  Measure.entry .capacity (by simp),Measure.entry .isEmpty (by simp)]

end Mapping

end ViveProofs.Ownership.Termination.Models
