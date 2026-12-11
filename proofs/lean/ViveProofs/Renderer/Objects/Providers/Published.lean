-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Providers.Origin
import ViveProofs.Exports.Emission
import ViveProofs.Diagnostics.Debug.Definition

/-! The provider index, worker translation unit and public ABI header agree on
    the prototypes contributed by the selected graph and its allocators. -/
namespace ViveProofs.Renderer.Objects.Providers
open Vive.Core Native
open Diagnostics.Debug.Definition (Includes joined)

private theorem includes (member : (name,params) ∈ providers) :
    Includes (foreignPrototype name params) (providerDeclarations providers) := by
  cases providers with
  | nil => cases member
  | cons h t =>
    let decls := (h::t).map fun (n,p) => foreignPrototype n p
    have m : foreignPrototype name params ∈ decls := List.mem_map.mpr ⟨_,member,rfl⟩
    have link : Includes (foreignPrototype name params) (HostABI.cLinkage (String.intercalate "\n" decls)) :=
      ((joined m _).before _).after _
    exact link.before _

theorem header {product : Vive.C.Export} (member : (name,params) ∈ product.providers) :
    Includes (foreignPrototype name params) product.interfaceHeader :=
  (includes member).before _

theorem translation (e : Exports.Emission r p g root entry product) (external_ : r.embedded = false)
    (member : (name,params) ∈ product.providers) :
    foreignPrototype name params ∈ product.unit.declarations ∧ Includes (foreignPrototype name params) product.code := by
  obtain ⟨body,_,made⟩ := e.declarations
  have hit : foreignPrototype name params ∈ product.unit.declarations := by
    rw [made,external_,←e.providers]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,member,rfl⟩)
  exact ⟨hit,(joined (List.mem_append_left _ hit) _).after _⟩

theorem inventory (e : Exports.Emission r p g root entry product) :
    (product.providers.map Prod.fst).Nodup ∧
    (∀ name params, (name,params) ∈ product.providers ↔ Origin entry.lowering.graph entry.lowering.layout (name,params)) ∧
    (∀ row ∈ product.providers, row.1 ≠ r.symbol ∧ row.1 ∉ entry.lowering.layout.typeNames) := by
  rw [e.providers]
  obtain ⟨_,_,c,free⟩ := callable e.prepared
  exact ⟨c.distinct,fun _ _ => origins (Names.callable e.prepared).2,free⟩

theorem issued_source {r : Exports.Request} (ok : r.emit p root = .ok product) :
    ∃ g named entry, p.reachableNamed root = .ok (g,named) ∧ Exports.Emission r p g root entry product ∧
      (product.providers.map Prod.fst).Nodup ∧
      ∀ name params, Origin entry.lowering.graph entry.lowering.layout (name,params) →
        (name,params) ∈ product.providers ∧ name ≠ r.symbol ∧ name ∉ entry.lowering.layout.typeNames ∧
        Includes (foreignPrototype name params) product.interfaceHeader ∧
        (r.embedded = false → Includes (foreignPrototype name params) product.code) := by
  obtain ⟨g,named,entry,chosen,emitted⟩ := Exports.emission ok
  obtain ⟨unique,iff_,valid⟩ := inventory emitted
  refine ⟨g,named,entry,chosen,emitted,unique,?_⟩
  intro name params orig
  have m := (iff_ name params).mpr orig
  obtain ⟨a,b⟩ := valid _ m
  exact ⟨m,a,b,header m,fun external_ => (translation emitted external_ m).2⟩

/-- An observable service declares the same provider prototypes as a
    standalone native function. The host still supplies their definitions. -/
theorem service (request : Vive.Compiler.Service.Prepared) (made : request.render = .ok unit) :
    ∃ ps, checkForeignSymbols request.lowering "main" true = .ok ps ∧
      ∀ row ∈ ps, foreignPrototype row.1 row.2 ∈ unit.declarations := by
  cases request
  obtain ⟨ps, checked, rendered⟩ := Result.bind_ok made
  obtain ⟨_, _, done⟩ := Result.bind_ok rendered
  cases done
  exact ⟨ps, checked, fun row member =>
    List.mem_append_right _ (List.mem_map.mpr ⟨row, member, rfl⟩)⟩

end ViveProofs.Renderer.Objects.Providers
