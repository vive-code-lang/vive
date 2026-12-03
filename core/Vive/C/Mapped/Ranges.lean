-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Storage
import Vive.C.Views.Admission

/-!
# Mapped owner and counted-data ranges

The application lends specific subobjects of a record, together with
the storage of its immediate counted fields. A writable result can
occupy a sibling subobject outside those loans. A size guard must
establish each byte extent before its use in the alias tests.
-/
namespace Vive.C.Mapped
open Core.ByteRanges (View valid valid_iff)

inductive Limit where
  | root (name : String)
  | capacity (b : Buffer)
  deriving DecidableEq, Repr

def rootView (h : Heap) (name : String) : View :=
  ⟨h.address (.object name),h.size (.object name),.read⟩

def Limit.Sized (h : Heap) : Limit → Prop
  | .root p => 0 < (h.size (.object p)).toNat
  | .capacity b => b.Sized h

def Limit.ready (h : Heap) : Limit → Prop
  | .root name => (rootView h name).fits
  | .capacity b => b.Fits h

def Limit.passes (rt : Views.Helpers) (h : Heap) : Limit → Bool
  | .root name => rt.valid (rootView h name)
  | .capacity b => b.passes h

theorem Limit.exact (link : Views.Helpers.Linked rt) (ok : Limit.Sized h t) : t.passes rt h ↔ t.ready h := by
  cases t with
  | root _ => simp [Limit.passes,link.valid,Limit.ready,valid_iff]
  | capacity b => exact Buffer.capacity ok

structure Borrow where
  area : Area
  edit : Bool := false
  deriving DecidableEq, Repr

structure Footprints where
  inputs : List Borrow := []
  results : List String := []
  limits : List Limit := []
  deriving DecidableEq, Repr

namespace Footprints

def regions (s : Footprints) :=
  (s.inputs.zipIdx.map fun (b,i) => Views.Region.view i b.edit) ++ (List.range s.results.length).map Views.Region.result

def object (s : Footprints) : Views.Region → Option Area
  | .view i _ => (s.inputs[i]?).map Borrow.area
  | .result i => (s.results[i]?).map fun n => .object (.object n)

def lookup (s : Footprints) (area : Area) : Option Views.Region :=
  s.regions.find? fun r => s.object r == some area

def addresses (s : Footprints) (h : Heap) : Views.Addresses where
  base := fun i => ((s.inputs[i]?).map (fun b => b.area.base h)).getD 0
  size := fun i => ((s.inputs[i]?).map (fun b => b.area.length h)).getD 0
  result := fun i => ((s.results[i]?).map (fun p => h.address (.object p))).getD 0

def Sized (s : Footprints) (h : Heap) :=
  (∀ c ∈ s.limits, c.Sized h) ∧ ∀ name ∈ s.results, h.size (.object name) = 8

def Ready (s : Footprints) (h : Heap) := ∀ t ∈ s.limits, t.ready h

def Admitted (s : Footprints) (h : Heap) := s.Ready h ∧ Views.Admitted (s.addresses h) s.regions

def bounded (s : Footprints) : Bool := s.inputs.all fun i => match i.area with
  | .buffer b => s.limits.contains (.capacity b)
  | _ => true

theorem size_exact (s : Footprints) (valid : s.Sized h) (pass : s.Ready h) (covered : s.bounded)
    (member : b ∈ s.inputs) : (b.area.length h).toNat = b.area.extent h := by
  have cap := List.all_eq_true.mp covered b member
  cases eq : b.area <;> try rfl
  case buffer buf =>
    have required : Limit.capacity buf ∈ s.limits := by simpa [eq] using cap
    exact Buffer.exact_bytes (valid.1 _ required) (pass _ required)

/-- A parsed address and length resolved to a region have the same
physical base and mathematical byte length as that logical region. -/
theorem resolves (s : Footprints) (valid : s.Sized h) (pass : s.Ready h) (covered : s.bounded)
    (hit : s.lookup area = some r) : r ∈ s.regions ∧
    (r.range (s.addresses h)).base = area.base h ∧ (r.range (s.addresses h)).size.toNat = area.extent h := by
  have found := List.find?_some hit
  have same : s.object r = some area := eq_of_beq found
  refine ⟨List.mem_of_find?_eq_some hit,?_⟩
  cases r with
  | view i mode =>
    obtain ⟨b,pos,rfl⟩ := Option.map_eq_some'.mp same
    simp only [Views.Region.range,addresses,pos,Option.map_some,Option.getD_some,true_and]
    exact ⟨rfl,s.size_exact valid pass covered (List.mem_of_getElem? pos)⟩
  | result i =>
    obtain ⟨name,pos,rfl⟩ := Option.map_eq_some'.mp same
    simp [Views.Region.range,Core.ByteRanges.resultAt,addresses,pos,Area.base,Area.extent,valid.2 _ (List.mem_of_getElem? pos)]

end Footprints

/-- The emitted wrapper may check its independent result objects
before checking any record. The final tests refer to the expanded
set of borrowed storage locations. -/
structure Guards where
  before : List Views.Test
  limits : List Limit
  after_ : List Views.Test

def Guards.pass (g : Guards) (s : Footprints) (rt : Views.Helpers) (h : Heap) :=
  let a := s.addresses h
  Views.passed a g.before rt && g.limits.all (Limit.passes rt h) && Views.passed a g.after_ rt

def Guards.Complete (g : Guards) (s : Footprints) :=
  g.limits = s.limits ∧ s.bounded ∧ Views.Covers s.regions (g.before ++ g.after_)

instance : Decidable (Guards.Complete g s) := by unfold Guards.Complete; infer_instance

theorem Guards.exact (ok : Guards.Complete g s) (link : Views.Helpers.Linked rt) (typed : s.Sized h) :
    g.pass s rt h ↔ s.Admitted h := by
  have limits : g.limits.all (Limit.passes rt h) ↔ s.Ready h := by
    rw [ok.1,List.all_eq_true]
    exact forall_congr' fun t => imp_congr_right fun m => Limit.exact link (typed.1 t m)
  have geometry := Views.Covers.linked ok.2.2 link (s.addresses h)
  simp only [Views.passed,List.all_append,Bool.and_eq_true] at geometry
  simp only [pass,Bool.and_eq_true,limits,Footprints.Admitted,← geometry,Views.passed]
  exact ⟨fun x => ⟨x.1.2,x.1.1,x.2⟩,fun x => ⟨⟨x.2.1,x.1⟩,x.2.2⟩⟩

end Vive.C.Mapped
