-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Motion.Unit
import Vive.Core.Native.ObjectC.Machine.Storage
import ViveProofs.Renderer.Motion.Facts

namespace ViveProofs.Renderer.Objects.Motion
open Vive.C.Objects.Motion
open Vive.C.Objects.Machine (Vars Slots)
open Vive.C.Scalar (Place Expr)
open Vive.C.Scalar.Motion (sources Memo Need)
open Renderer.Motion (cell)
open Words (number)

open Vive.C.Objects.Machine (get lookup index scalar contents Datum address)
open Vive.Core.Native.ObjectC.Machine (convert_word)
variable {s : Slots} {vs : Vars} {e : Expr}

abbrev Known (vs : Vars) (s : Slots) (p : Place) :=
  localWord vs p = true ∧ ∃ v, get vs s p = some (.number v)

abbrev Supplies (vs : Vars) (s : Slots) (xs : List Place) := ∀ p ∈ xs, Known vs s p

theorem read (wide : localWord vs p = true) (got : get vs s p = some (.number v)) :
    lookup vs s (.outer p) = some (cell v) := by
  cases p <;> simp [localWord] at wide <;> simp [lookup,scalar,wide,got,contents,convert_word,cell]

private def words (s : Slots) : Vive.C.Scalar.Store := fun i =>
  match s[i]?.join with
  | some (.number v) => some (cell v)
  | _ => none

private theorem both (known : Known vs s p) :
    ∃ v, words s (address vs p) = some (cell v) ∧ lookup vs s (.outer p) = some (cell v) := by
  obtain ⟨wide,v,got⟩ := known
  obtain ⟨i,loc,at_⟩ := Option.bind_eq_some.mp got
  exact ⟨v,by simp only [words,address,loc,Option.getD_some,at_],read wide got⟩

/-- Interpret the same total scalar formula over a mixed slot array.
    Its mentioned words have initialized uint64_t cells. -/
theorem total (safe : Vive.C.Scalar.Motion.Formula e) (ready : Supplies vs s (sources e)) :
    ∃ v, e.eval (lookup vs s) = some (number v) := by
  have all : Renderer.Motion.Full (address vs) (words s) (sources e) := by
    intro p hp
    obtain ⟨v,h,_⟩ := both (ready p hp)
    exact ⟨v,h⟩
  obtain ⟨v,h⟩ := Renderer.Motion.total (ops := .specified) safe all
  refine ⟨v,(Scoped.reads_value e ?_).trans h⟩
  intro o ho
  cases o with
  | temp _ => rfl
  | outer p =>
    obtain ⟨v,a,b⟩ := both (ready p (List.mem_filterMap.mpr ⟨_,ho,rfl⟩))
    exact b.trans a.symm

abbrev Kept (vs : Vars) (s t : Slots) (p : Place) := get vs t p = get vs s p

structure Equation (vs : Vars) (s : Slots) (held : Cache) (m : Memo) : Prop where
  inputs : Supplies vs s (sources m.expr)
  value : ∃ v, held.lookup m.key = some v ∧ m.expr.eval (lookup vs s) = some (number v)

structure Ready (vs : Vars) (s : Slots) (held : Cache) (need : Need) : Prop where
  inputs : Supplies vs s need.inputs
  saved : ∀ m ∈ need.saved, Equation vs s held m

theorem moved (before : Equation vs s held m) (slots : ∀ p ∈ sources m.expr, Kept vs s t p)
    (cache : next.lookup m.key = held.lookup m.key) : Equation vs t next m := by
  obtain ⟨args,v,captured,calc_⟩ := before
  have kept : Supplies vs t (sources m.expr) := by
    intro p hp
    unfold Known
    rw [slots p hp]
    exact args p hp
  refine ⟨kept,v,cache.trans captured,(Scoped.reads_value m.expr ?_).trans calc_⟩
  intro o ho
  cases o with
  | temp _ => rfl
  | outer x =>
    have hx : x ∈ sources m.expr := List.mem_filterMap.mpr ⟨_,ho,rfl⟩
    obtain ⟨wide,v,got⟩ := args x hx
    exact (read wide ((slots x hx).trans got)).trans (read wide got).symm

theorem empty : Ready vs s held {} := ⟨by simp [Supplies],by simp⟩

theorem enough (h : Ready vs s held n) (cover : n.covers k) : Ready vs s held k :=
  ⟨fun p hp => h.inputs p (cover.1 hp),fun m hm => h.saved m (cover.2 hm)⟩

theorem updated (before : Ready vs s held n) (ok : Retains stable fresh n k)
    (same : ∀ x, stable x → Kept vs s t x) (known : ∀ x, fresh x → Known vs t x) :
    Ready vs t held k := by
  constructor
  · intro x hx
    rcases ok.1 _ hx with new | ⟨have_,kept⟩
    · exact known x new
    · unfold Known
      rw [same _ kept]
      exact before.inputs x have_
  · intro m hm
    obtain ⟨prev,args⟩ := ok.2 _ hm
    exact moved (before.saved m prev) (fun p hp => same p (args p hp)) rfl

end ViveProofs.Renderer.Objects.Motion
