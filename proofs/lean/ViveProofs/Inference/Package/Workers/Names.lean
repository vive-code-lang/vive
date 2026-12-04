-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Workers.Sources
import ViveProofs.Wire.Component
import ViveProofs.Effects.Package.Names

/-! A public physical instance key identifies both the consumer
    package and the logical worker. Private and public workers
    have disjoint encodings, as do instances and ordinary members. -/

namespace ViveProofs.Inference.Package.Workers

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (RequiredUnits memberName physicalName)
open Vive.Surface.Package.RequiredUnits (instanceSymbol)
open Vive.Identifier (component)
open Wire.Component (boundary injective)
open Effects.Package (segment_char physical_parts)

def components (consumer : Option String) (worker : String) : List Char :=
  match consumer with
  | some name => (component name).toList ++ '_' :: (component worker).toList
  | none => (component worker).toList

theorem format (owner : Option String) (worker : String) :
    (instanceSymbol owner worker).toList = "mixed_instance_".toList ++ components owner worker := by
  cases owner <;> simp [instanceSymbol,components,List.append_assoc]

private theorem single {worker pkg : String} {rest : List Char}
    (h : (component worker).toList = (component pkg).toList ++ '_' :: rest) : False := by
  have suffix := (boundary (xs := []) (by simpa using h)).2
  cases suffix

theorem symbol_iff (x y : Option String) (a b : String) :
    instanceSymbol x a = instanceSymbol y b ↔ x = y ∧ a = b := by
  refine ⟨fun h => ?_,fun ⟨e,f⟩ => by rw [e,f]⟩
  have eq := congrArg String.toList h
  simp only [format,List.append_right_inj] at eq
  cases x <;> cases y <;> simp only [components] at eq
  · exact ⟨rfl,injective.mp (congrArg String.mk eq)⟩
  · exact (single eq).elim
  · exact (single eq.symm).elim
  · obtain ⟨rfl,tail⟩ := boundary eq
    exact ⟨rfl,injective.mp (congrArg String.mk (List.cons.inj tail).2)⟩

theorem apart_physical (x : Option String) (worker : String) (parts : List String) :
    instanceSymbol x worker ≠ physicalName parts := by
  intro h
  have e := congrArg String.toList h
  rw [format,physical_parts] at e
  change "mixed".toList ++ ("_instance_".toList ++ _) = _ at e
  have tail := List.append_cancel_left e
  have tagged : 'i' ∈ "_instance_".toList ++ components x worker := by simp
  rw [tail] at tagged
  rcases segment_char tagged with bad | digit
  · cases bad
  · exact (by decide : 'i' ∉ "0123456789abcdef".toList) digit

theorem apart_member (x : Option String) (worker pkg mod key : String) :
    instanceSymbol x worker ≠ memberName pkg mod key := apart_physical x worker _

def owner (required : RequiredUnits) (consumer name : String) :=
  if required.names.contains name then some consumer else none

theorem worker (req : RequiredUnits) (consumer targets) (origin : f.templateOrigin = some o) :
    req.symbol consumer targets f = instanceSymbol (owner req consumer o.declaration) f.decl.name.text := by
  simp [RequiredUnits.symbol,owner,origin]

theorem Read.public_name (h : Read scope locals (entries scope) {} req occupied) (stored : r ∈ entries scope)
    (declared : o.declaration = r.key) (orig : f.templateOrigin = some o) :
    req.symbol consumer targets f = instanceSymbol (some consumer) f.decl.name.text := by
  have seen : req.names.contains o.declaration := (h.registered _).mpr ⟨r,stored,declared.symm⟩
  simp [worker _ _ _ orig,owner,seen]

/-- Equality of the actual physical symbols recovers the logical
    names and the optional consumer identity even across pipelines. -/
theorem physical_iff (a b : RequiredUnits) (x y targets targets') (fst : f.templateOrigin = some o)
    (snd : g.templateOrigin = some p) :
    a.symbol x targets f = b.symbol y targets' g ↔
      owner a x o.declaration = owner b y p.declaration ∧ f.decl.name.text = g.decl.name.text := by
  rw [worker _ _ _ fst,worker _ _ _ snd,symbol_iff]

theorem consumer_apart (a b : RequiredUnits) (diff : x ≠ y) (left : a.names.contains o.declaration)
    (orig : f.templateOrigin = some o) (other : g.templateOrigin = some p) :
    a.symbol x targets f ≠ b.symbol y targets' g := by
  rw [ne_eq,physical_iff _ _ _ _ _ _ orig other]
  simp [owner,left,diff]

end ViveProofs.Inference.Package.Workers
