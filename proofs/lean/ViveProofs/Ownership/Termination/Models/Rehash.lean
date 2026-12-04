-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Map

/-!
# Validity across clearing, resizing and repairing a hash map

The checked map models retain a valid table under both
outcomes. Their guarantees cover the load and probe
invariants across a complete rehash or deletion repair.
The public role receives the resulting owner directly.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Library.Adapter (Layout)
open ViveProofs.Libraries.Authored.Catalog (scalar)

namespace Mapping
open Library.WordMap

namespace Clearing

def layout := scalar 1
def io : Interface := ⟨[.table],fun _ => [.table]⟩

private theorem covered : Covered io (layout.spec Clear.spec) := by
  rintro ⟨⟨v,h⟩,_⟩ policy mem
  let req : Clear.Request := ⟨v,h.layout.fits,policy,mem⟩
  refine ⟨req,rfl,rfl,rfl,(⟨Table.blank v.width,Table.blank_valid h.layout⟩,()),?_⟩
  exact Keeps.prefix_ (l := layout) ⟨rfl,rfl⟩ (Clear.spec req)

def entry := fromCatalog io (spec := layout.spec Clear.spec) ViveProofs.Libraries.Authored.Catalog.Map.clear.read? covered
end Clearing

namespace Resize

def layout (op : Size.Operation) := scalar (if op = .fit then 1 else 2)
def io (op : Size.Operation) : Interface := ⟨if op = .fit then [.table] else [.table,.word],fun _ => [.table]⟩

private theorem post (op : Size.Operation) (r : Size.Request op) :
    ∃ data, Library.Prefix (encoded [Cell.table] data) ((layout op).spec Size.spec r).out := by
  refine ⟨(⟨r.outcome.table,r.guarantee.valid⟩,()),?_⟩
  have valid : Keeps (layout op) := by cases op <;> exact ⟨rfl,rfl⟩
  have same := valid.prefix_ (Size.spec r)
  cases op <;> exact same

private theorem covered (op : Size.Operation) : Covered (io op) ((layout op).spec (Size.spec (q := op))) := by
  cases op
  case reserve | shrink =>
    rintro ⟨⟨v,h⟩,k,_⟩ policy mem
    exact ⟨⟨v,h,k,policy,mem⟩,rfl,rfl,rfl,post _ _⟩
  case fit =>
    rintro ⟨⟨v,h⟩,_⟩ policy mem
    exact ⟨⟨v,h,0,policy,mem⟩,rfl,rfl,rfl,post _ _⟩

def entry (op : Size.Operation) := fromCatalog (io op) (spec := (layout op).spec (Size.spec (q := op)))
  (fun g q => (Size.paths g op).project? (layout op) q) (covered op)
end Resize

namespace Removal

def layout (pair : Bool) : Layout :=
  let ps := if pair then [0,1,2,3] else [0,1,3]
  ⟨ps.map Layout.Place.input,.original,ps.map Layout.Place.output,ps.map Layout.Place.output⟩

def io (b pair : Bool) : Interface :=
  ⟨[.table,if b then .key else .word,.vacant] ++ (if pair then [.vacant] else []),fun _ => [.table]⟩

private theorem post (b pair : Bool) (r : KeyRequest) : ∃ data, Library.Prefix (encoded [Cell.table] data)
    ((layout pair).spec (Remove.spec (.provider b)) r).out := by
  refine ⟨(⟨Remove.result r.table r.key,(Remove.guarantee r.valid r.key).valid⟩,()),?_⟩
  have keep : Keeps (layout pair) := by cases pair <;> exact ⟨rfl,rfl⟩
  exact keep.prefix_ (Remove.spec (.provider b) r)

private theorem covered (b pair : Bool) : Covered (io b pair) ((layout pair).spec (Remove.spec (.provider b))) := by
  cases pair <;> cases b <;> rintro ⟨⟨v,h⟩,k,_⟩ policy mem <;> exact ⟨⟨v,h,k,policy,mem⟩,rfl,rfl,rfl,post _ _ _⟩

def entry (b : Bool) (pair := false) := fromCatalog (io b pair) (spec := (layout pair).spec (Remove.spec (.provider b)))
  (ViveProofs.Libraries.Authored.Catalog.Map.remove b pair).read? (covered b pair)
end Removal

namespace Membership

def layout := scalar 2 true
def io : Interface := ⟨[.table,.word,.vacant],fun _ => [.table]⟩

private theorem covered : Covered io (layout.spec (Inspect.spec .contains)) := by
  rintro ⟨⟨v,h⟩,k,_,_⟩ policy mem
  let r : KeyRequest := ⟨v,h,k,policy,mem⟩
  exact ⟨r,rfl,rfl,rfl,(⟨v,h⟩,()),Keeps.prefix_ (l := layout) ⟨rfl,rfl⟩ (Inspect.spec .contains r)⟩

def entry := fromCatalog io (spec := layout.spec (Inspect.spec .contains))
  (fun g q => (Inspect.paths g .contains).project? layout q) covered
end Membership

namespace Release

def layout := scalar 1
def io : Interface := ⟨[.table],fun _ => []⟩

private theorem covered : Covered io (layout.spec (Inspect.spec .release)) := by
  rintro ⟨⟨v,h⟩,_⟩ policy mem
  exact ⟨⟨v,h,0,policy,mem⟩,rfl,rfl,rfl,(),rfl⟩

def entry := fromCatalog io (spec := layout.spec (Inspect.spec .release))
  (fun g q => (Inspect.paths g .release).project? layout q) covered
end Release

def entries := maps ++ [Clearing.entry,Resize.entry .reserve,Resize.entry .fit,Resize.entry .shrink,Removal.entry true,
  Removal.entry false,Membership.entry,Release.entry]

end Mapping

end ViveProofs.Ownership.Termination.Models
