-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Arguments
import Vive.Compiler.Rendered.Export

/-! Establish the source input contract needed by the optimizer. Its
    correspondence preserves the root's physical parameter roles. -/
namespace ViveProofs.Exports
open Vive.Core Native.ScalarC Reference FrameOccupancy
open FrameOccupancy.Composition (Inputs Shaped layout Layout)
open Vive.Compiler.Correspondence
open Vive.Compiler.Rendered (Artifact Path)

private theorem shape {t : Ty} (domain : t.intDomain? = some d) (w : UInt64) :
    t.isByteView = false ∧ Shaped recs (layout recs t) (integerValue d w) := by
  cases t <;> cases domain
  all_goals refine ⟨rfl,?_⟩
  case word.refl =>
    have different : IntDomain.word ≠ .octet := by intro eq; cases eq
    simp [integerValue, layout, different, Shaped.word]
  case octet.refl => simp [integerValue, layout, Shaped.octet]
  case integer.refl =>
    simp only [integerValue, layout, Layout.integer]
    split <;> constructor

theorem arity (sig : Signature q adapter ds out) : q.decl.args.length = ds.length + 1 := by
  simpa using congrArg List.length sig.declared

private theorem mode (sig : Signature q adapter ds out) {i : Nat} (hit : q.decl.args[i]? = some slot) :
    slot.live = decide (i < ds.length) := by
  apply sig.occupancy (slot,i)
  apply List.mem_zipIdx_iff_getElem?.mpr
  rw [Proc.slots, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1, hit]

private theorem active (sig : Signature q adapter ds out) (bound : Carriers ds xs)
    {i : Nat} (hit : q.decl.args[i]? = some slot) (live : slot.live) :
    slot.ty.isByteView = false ∧ ∃ value, (arguments ds xs)[i]! = some value ∧ Shaped recs (layout recs slot.ty) value := by
  have hi : i < ds.length := by simpa [mode sig hit] using live
  let d := ds[i]
  have at_ : ds[i]? = some d := getElem?_pos ..
  obtain ⟨n, num, _⟩ := bound.range _ _ at_
  have domain : slot.ty.intDomain? = some d := by
    have := congrArg (fun l : List (Option IntDomain) => l[i]?) sig.declared
    simpa [List.getElem?_append, hi, hit, d] using this
  obtain ⟨notBytes,typed⟩ := shape (recs := recs) domain (intWord n)
  refine ⟨notBytes, _, ?_, typed⟩
  rw [CallInventory.value_eq_join, argument at_ num]
  rfl

theorem supplied (sig : Signature q adapter ds out) (bound : Carriers ds xs) :
    Inputs recs q.decl (arguments ds xs) := by
  have size := arity sig
  refine ⟨by simp [size],?_,?_,?_⟩
  · intro i slot hit
    rw [← CallInventory.value_eq_join]
    cases in_ : slot.live
    · have lower : ds.length ≤ i := by
        have := mode sig hit
        simp [in_] at this
        omega
      have := (List.getElem?_eq_some_iff.mp hit).1
      have last : i = ds.length := by omega
      simp [CallInventory.value_eq_join, arguments, last]
    · obtain ⟨_,_,val,_⟩ := active (recs := recs) sig bound hit in_
      rw [val]
      rfl
  · intro i slot hit on bytes
    have h := (active (recs := recs) sig bound hit on).1
    rw [bytes] at h
    cases h
  · intro i slot hit on
    exact (active sig bound hit on).2

private theorem corresponding (same : Link.SameFrame a b) {i : Nat} (found : a.args[i]? = some slot) :
    ∃ other, b.args[i]? = some other ∧ other.ty = slot.ty ∧ other.live = slot.live := by
  have first := (List.getElem?_eq_some_iff.mp found).1
  have second : i < b.args.length := same.1 ▸ first
  have next : b.args[i]? = some b.args[i] := getElem?_pos ..
  have h := congrArg (fun l : List Link.Place => (l[i]?).map fun place => (place.ty,place.entry)) same.2.1.symm
  simp only [Link.places, List.getElem?_map, Proc.slots,
    List.getElem?_append_left first, List.getElem?_append_left second, found, next] at h
  exact ⟨_, next, Prod.mk.inj (Option.some.inj h)⟩

private theorem inputs_of_frame (same : Link.SameFrame a b) (typed : Inputs rs b args) : Inputs rs a args := by
  refine ⟨typed.arity.trans same.1.symm,?_,?_,?_⟩
  · intro i s hit
    obtain ⟨_,found,_,live⟩ := corresponding same hit
    exact (typed.present _ _ found).trans live
  · intro i s hit live view
    obtain ⟨_,found,layout,holds⟩ := corresponding same hit
    exact typed.views _ _ found (by rw [holds]; exact live) (by rw [layout]; exact view)
  · intro i s hit live
    obtain ⟨_,found,layout,holds⟩ := corresponding same hit
    simpa only [layout] using typed.stored _ _ found (by rw [holds]; exact live)

theorem same_frame (path : Path source root target policyKind)
    (left : source.findProc? root = some a) (right : target.findProc? root = some b) :
    Link.SameFrame a.decl b.decl := by
  cases path with
  | direct =>
    cases Option.some.inj (left.symm.trans right)
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | optimized proof =>
    cases proof with
    | exact c =>
      obtain ⟨_,_,s,t,body⟩ := c.forward.lookup _ c.forward.rootMem
      cases Option.some.inj (left.symm.trans s)
      cases Option.some.inj (right.symm.trans t)
      exact body.header.1
    | projected c =>
      obtain ⟨_,_,s,t,⟨body⟩⟩ := c.workers.lookup _ c.workers.rootMem
      cases Option.some.inj (left.symm.trans s)
      cases Option.some.inj (right.symm.trans t)
      exact body.layout

theorem source_inputs (c : Artifact source root action family policyKind) (bound : Carriers c.call.inputs xs) :
    Inputs source.records c.original.decl (arguments c.call.inputs xs) :=
  inputs_of_frame (same_frame c.path c.found c.call.image.selected) (supplied c.call.shape bound)

end ViveProofs.Exports
