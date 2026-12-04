-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Naming.Collisions
import ViveProofs.Cost.Inlining.Source

/-! Recover the actual output names, uniqueness, and total number of candidate probes from a successful product. -/
namespace ViveProofs.Cost.Naming

open Vive Vive.Surface.NameSupply

open Vive.Source Vive.Surface.Export
open Inlining (ReadyPlan retained definitions generated)
open Symbols

variable {parts : Retained.Frames}

@[simp] theorem definition_name (d : Declaration) (symbols : Names) (hidden : Bool) (body : Array Line) :
    nameOf (definition d symbols hidden body) = resolve symbols (nameOf d) := rfl

theorem rebuild_name (h : rebuild d symbols decls selected private_ checks = .ok e) :
    nameOf e = resolve symbols (nameOf d) := by
  obtain ⟨rows,_,eq⟩ := Core.Result.bind_ok h
  cases Except.ok.inj eq
  exact definition_name ..

theorem physical (p : Export.Prepared i g) (index : Export.Indexed i.frameIndex)
    (ready : ReadyPlan i g m sym parts) (mem : n ∈ retained i g parts) :
    nameOf (parts.bodies.get! n) = n := by
  obtain ⟨_,d,raw,_,hit,fetch,_⟩ := Inlining.placement p ready mem
  have source := index.identity n d (p.decls ▸ hit)
  have rebuilt := ((Inlining.binding ready).mp fetch).2
  have eq := rebuild_name rebuilt
  change nameOf raw = resolve {} (nameOf (g.decls.get! n)) at eq
  rw [Inlining.read_decl fetch,eq,Inlining.read_decl hit,source]
  simp [resolve]

abbrev target (i : Input) (g : Graph) (sym : Option String) (parts : Retained.Frames) :=
  resolve (symbolMap i (Export.requested sym) (retained i g parts))

theorem exported_name (p : Export.Prepared i g) (index : Export.Indexed i.frameIndex)
    (ready : ReadyPlan i g m sym parts) (mem : n ∈ retained i g parts) :
    nameOf (Inlining.publicBody i g sym parts n) = target i g sym parts n := by
  unfold Inlining.publicBody publish
  rw [definition_name,physical p index ready mem]

theorem names (p : Export.Prepared i g) (index : Export.Indexed i.frameIndex) (ready : ReadyPlan i g m sym parts) :
    (definitions i g sym parts).map nameOf = (retained i g parts).map (target i g sym parts) := by
  rw [definitions,List.map_map]
  exact List.map_congr_left (fun _ mem=>exported_name p index ready mem)

theorem starts (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex) (ready : ReadyPlan i g m sym parts) :
    ∃ d ds, definitions i g sym parts = d :: ds ∧ nameOf d = Export.requested sym := by
  obtain ⟨xs,h⟩ := Inlining.root_first ready
  unfold definitions; rw [h,List.map_cons]
  refine ⟨_,_,rfl,?_⟩
  rw [exported_name p idx ready (by simp [h])]
  exact root_name ..

theorem protected_names (a : Option Inventory) (key target : String) (order : List String) :
    Compatible (verbatim a target) key target order := by
  intro x _ h
  have ne := h.2
  unfold verbatim at ne
  simp only [Bool.and_eq_true,bne_iff_ne] at ne
  exact ne.2

theorem names_distinct (p : Export.Prepared i g) (index : Export.Indexed i.frameIndex) (ready : ReadyPlan i g m sym parts) :
    ((definitions i g sym parts).map nameOf).Nodup := by
  rw [names p index ready]
  have before : (retained i g parts).Nodup := (Inlining.ordered p).sublist List.filter_sublist
  exact (injective (imports:=i.imported) (protected_names i.authored i.entry (Export.requested sym) (retained i g parts))).nodup before

def searches (i : Input) (g : Graph) (sym : Option String) (parts : Retained.Frames) :=
  (number (verbatim i.authored (Export.requested sym)) i.imported i.entry (Export.requested sym) (retained i g parts)).serial - 1

theorem searches_le (i : Input) (g : Graph) (sym : Option String) (parts : Retained.Frames) :
    searches i g sym parts ≤ i.imported.size + 1 + (definitions i g sym parts).length := by
  rw [definitions,List.length_map]
  exact (probes ..).1

structure Publication (i : Input) (g : Graph) (m : Surface.CallPlan.Mode) (sym : Option String) (parts : Retained.Frames)
    (out : Product) : Prop where
  prepared : Export.Prepared i g
  available : Export.Available i g sym
  ready : ReadyPlan i g m sym parts
  names : (generated i out).map nameOf = (retained i g parts).map (target i g sym parts)
  root : ∃ d ds, generated i out = d :: ds ∧ nameOf d = Export.requested sym
  distinct : ((generated i out).map nameOf).Nodup
  bound : searches i g sym parts ≤ i.imported.size + 1 + (generated i out).length

theorem publication (idx : Export.Indexed i.frameIndex) (ok : produce i m sym = .ok out) :
    ∃ g parts, Publication i g m sym parts out := by
  obtain ⟨g,_,p,v,_,_⟩ := (Inlining.product ..).mp ok
  obtain ⟨parts,ready,layout⟩ := Inlining.issued p ok
  have eq := Inlining.generated_eq layout
  refine ⟨g,parts,p,v,ready,?_,?_,?_,?_⟩ <;> rw [eq]
  · exact names p idx ready
  · exact starts p idx ready
  · exact names_distinct p idx ready
  exact searches_le ..

theorem source_names (built : Surface.Program.exportInputs p entries path = .ok i)
    (issued : produce i m sym = .ok out) :
    ((generated i out).map nameOf).Nodup ∧ ∃ d ds, generated i out = d :: ds ∧ nameOf d = Export.requested sym := by
  obtain ⟨_,_,h⟩ := publication (Inlining.inputs built).indexed issued
  exact ⟨h.distinct,h.root⟩

end ViveProofs.Cost.Naming
