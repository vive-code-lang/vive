-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Facts
import ViveProofs.Renderer.Motion.Formula
import ViveProofs.Renderer.Scope.Cells

/-! A physical cell stores the exact word of its recorded expression
    in the current store. The input and expression facts depend only
    on the mentioned cells, independent of other private storage. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
open Words (number)
variable {a : Address} {s t : Store} {m : Memo} {n k : Need}

def Reserved (s : Store) (i : Nat) := ∃ val, s i = some ⟨.u64,val,true⟩
abbrev Space (keys : List Place) (a : Address) (s : Store) := ∀ p ∈ keys, Reserved s (a p)
structure Stored (a : Address) (s : Store) (m : Memo) : Prop where
  full : Full a s (sources m.expr)
  value : ∃ v, s (a m.key) = some (cell v) ∧ m.expr.eval (get a s) = some (number v)

structure Facts (n : Need) (a : Address) (s : Store) : Prop where
  inputs : Full a s n.inputs
  saved : ∀ m ∈ n.saved, Stored a s m

abbrev Ready (keys : List Place) (n : Need) (a : Address) (s : Store) := Space keys a s ∧ Facts n a s
abbrev Same (a : Address) (s t : Store) (xs : List Place) := ∀ p ∈ xs, t (a p) = s (a p)

theorem expression (stable : Same a s t (sources e)) :
    e.eval (get a t) ops = e.eval (get a s) ops := by
  apply Scoped.reads_value
  intro o h
  cases o with
  | temp _ => rfl
  | outer p => exact stable p (List.mem_filterMap.mpr ⟨.outer p,h,rfl⟩)

theorem enough (h : n.covers k) (ok : Facts n a s) : Facts k a s :=
  ⟨fun _ hit => ok.inputs _ (h.1 hit),fun _ hit => ok.saved _ (h.2 hit)⟩

theorem stable_inputs (same : Same a s t xs) (before : Full a s xs) : Full a t xs := by
  intro p hp
  simpa only [Set,same p hp] using before p hp

theorem kept (eq : Same a s t m.cells) (holds : Stored a s m) : Stored a t m := by
  obtain ⟨key,rest⟩ := List.forall_mem_cons.mp eq
  obtain ⟨v,hx,hy⟩ := holds.value
  exact ⟨stable_inputs rest holds.full,v,key.trans hx,(expression rest).trans hy⟩

theorem moved (eq : Same a s t n.cells) (ok : Facts n a s) : Facts n a t := by
  obtain ⟨inputs,saved⟩ := List.forall_mem_append.mp eq
  constructor
  · intro p hp
    simpa only [Set,inputs p hp] using ok.inputs p hp
  · intro m hm
    apply kept _ (ok.saved m hm)
    intro p hp
    exact saved p (List.mem_flatMap.mpr ⟨m,hm,hp⟩)

theorem maintained (both : n.covers k) (same : Same a s t (keys ++ k.cells))
    (ready : Ready keys n a s) : Ready keys k a t := by
  obtain ⟨alloc,held⟩ := List.forall_mem_append.mp same
  refine ⟨?_,moved held (enough both ready.2)⟩
  intro p h
  simpa only [Reserved,alloc p h] using ready.1 p h

theorem values (can : CanAdd keys a n m) (ok : Facts n a s) : Full a s (sources m.expr) := by
  intro p hp
  rcases can.2.1 p hp with param | earlier
  · exact ok.inputs p param
  · obtain ⟨tmp,hit,rfl⟩ := List.mem_map.mp earlier
    obtain ⟨v,h,_⟩ := (ok.saved tmp hit).value
    exact ⟨v,h⟩

end ViveProofs.Renderer.Motion
