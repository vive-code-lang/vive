-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Catalog
import ViveProofs.Libraries.Authored.Catalog.Vector

/-!
# Splitting a vector at a declared index

The existing transfer proof establishes the input owner,
vacant suffix and index roles. On success both resulting
vectors satisfy their representation invariant. On refusal
the original vector retains its invariant.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Library.Adapter (Layout)
open Library.WordVector

namespace Split

abbrev Request := Transfer.Request .splitOff

def layout := ViveProofs.Libraries.Authored.Catalog.packed [some 0,some 1,none] 2
def io : Interface := ⟨[.vec,.word,.vacant],fun b => if b then [.vec,.word,.vec] else [.vec]⟩

private theorem post (r : Request) :
    ∃ data, Library.Prefix (encoded (io.post (layout.spec Transfer.Request.spec r).ok) data)
      (layout.spec Transfer.Request.spec r).out := by
  let first : Vector := ⟨r.remainder,r.sourceValid.1⟩
  simp only [Layout.spec,Function.comp_apply,Transfer.Request.spec,Transfer.Request.output,Transfer.Request.returned]
  cases yes : r.ok with
  | false => exact ⟨(first,()),rfl⟩
  | true =>
    let second : Vector := ⟨r.joined,(Transfer.Request.splitOff yes).2.2.2.1⟩
    exact ⟨(first,r.index,second,()),rfl⟩

private theorem covered : Covered io (layout.spec (Transfer.Request.spec (q := .splitOff))) := by
  rintro ⟨⟨v,h⟩,k,_,_⟩ policy mem
  exact ⟨⟨v,h,k,policy,mem⟩,rfl,rfl,rfl,post _⟩

def entry := fromCatalog io (spec := layout.spec (Transfer.Request.spec (q := .splitOff)))
  ViveProofs.Libraries.Authored.Catalog.Vector.splitOff.read? covered

end Split

end ViveProofs.Ownership.Termination.Models
