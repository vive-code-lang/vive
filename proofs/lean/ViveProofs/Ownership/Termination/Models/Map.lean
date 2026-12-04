-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Catalog
import ViveProofs.Libraries.Authored.Catalog.Map

/-!
# Source contracts for word hash maps

Initialization produces a table with valid layout, load,
distinct keys and probe reachability. The checked write
catalog preserves these properties through insertion, update
and allocation refusal. A read requires borrowed inputs for
the table and key. Their encoded roles are the arguments of
the existing finite lookup model.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Library.Adapter (Layout)
open ViveProofs.Libraries.Authored.Catalog (scalar packed)

namespace Mapping
open Library.WordMap

namespace Create

def layout := ViveProofs.Libraries.Authored.Catalog.packed [none,some 0] 1
def io : Interface := ⟨[.vacant,.word],fun b => if b then [.table] else []⟩

private theorem post (r : Init.Request) :
    ∃ data, Library.Prefix (encoded (io.post (layout.spec Init.spec r).ok) data) (layout.spec Init.spec r).out := by
  simp only [Layout.spec,Function.comp_apply,Init.spec,Init.output]
  cases h : r.result with
  | none => exact ⟨(),rfl⟩
  | some table => exact ⟨(⟨table,(Init.Request.success h).2.1⟩,()),rfl⟩

private theorem covered : Covered io (layout.spec Init.spec) := by
  rintro ⟨_,cap,_⟩ policy mem
  exact ⟨⟨cap,policy,mem⟩,rfl,rfl,rfl,post _⟩

def entry := fromCatalog io (spec := layout.spec Init.spec) ViveProofs.Libraries.Authored.Catalog.Map.init.read? covered
end Create

namespace Modify

def layout (op : Write.Operation) := scalar 3 (op == .insert) [1,2]
def io (op : Write.Operation) : Interface :=
  ⟨if op = .insert then [.table,.word,.word,.vacant] else [.table,.word,.word],fun _ => [.table]⟩

private theorem post (op : Write.Operation) (r : Write.Request) :
    ∃ data, Library.Prefix (encoded [Cell.table] data) ((layout op).spec (Write.spec op) r).out := by
  refine ⟨(⟨r.final op,(r.guarantee op).valid⟩,()),?_⟩
  exact Keeps.prefix_ (l := layout op) ⟨rfl,rfl⟩ (Write.spec op r)

private theorem covered (op : Write.Operation) : Covered (io op) ((layout op).spec (Write.spec op)) := by
  cases op
  · rintro ⟨⟨v,h⟩,a,b,_,_⟩ policy mem
    exact ⟨⟨v,h,a,b,policy,mem⟩,rfl,rfl,rfl,post _ _⟩
  · rintro ⟨⟨v,h⟩,a,b,_⟩ policy mem
    exact ⟨⟨v,h,a,b,policy,mem⟩,rfl,rfl,rfl,post _ _⟩

def entry (op : Write.Operation) := fromCatalog (io op) (spec := (layout op).spec (Write.spec op))
  (fun g q => (Write.paths g op).project? (layout op) q) (covered op)
end Modify

namespace Lookup

def layout := ViveProofs.Libraries.Authored.Catalog.Map.keyed false
def io : Interface := ⟨[.viewMap,.key,.vacant],fun _ => []⟩

private theorem covered : Covered io (layout.spec (Inspect.spec .get)) := by
  rintro ⟨⟨v,h⟩,k,_,_⟩ policy mem
  exact ⟨⟨v,h,k,policy,mem⟩,rfl,rfl,rfl,(),rfl⟩

def entry := fromCatalog io (spec := layout.spec (Inspect.spec .get))
  (fun g q => (Inspect.paths g .get).project? layout q) covered
end Lookup

end Mapping

def maps := [Mapping.Create.entry,Mapping.Modify.entry .insert,Mapping.Modify.entry .upsert,Mapping.Lookup.entry]

end ViveProofs.Ownership.Termination.Models
