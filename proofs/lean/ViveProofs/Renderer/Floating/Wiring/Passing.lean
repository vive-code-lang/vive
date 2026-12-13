-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Group.Cells

/-!
# Transferring physical objects across a numeric call

A pointer argument receives the same allocated cell. A value
argument reads its live parameter representation, with a C
conversion to the same carrier. It also yields the same cell.
These results apply to either an ordinary worker or a terminal
handler with the stated parameter layout.
-/

namespace ViveProofs.Renderer.Floating.Wiring

open Vive.Core Reference
open Vive.C.Scalar (Variable Invocation Actual Store)
open Reference.SlotTransfer
open Native.FloatingC.Wiring (Layout)
open FrameOccupancy.Composition (Inputs)
open Group (Carries)

def Cells (vs : List Variable) (s : Slots) (store : Store) :=
  ∀ (i : Nat) v, vs[i]? = some v → Carries v.ty s[i]? (store i)

structure Physical (w : Layout) (s : Slots) (store : Store) : Prop where
  distinct : w.Distinct
  inside : ∀ {i v}, w.vars i = some v → i < s.size
  cells : Flow.Space w.vars w.addr store s

def Kinds (w : Layout) := ∀ (j : Nat) v a, w.params[j]? = some v → w.decl.args[j]? = some a →
  Native.FloatingC.Flow.storage a.ty = some v.ty

abbrev copied (w : Layout) (s : Store) := w.site.transferred w.params w.addr s

variable {w : Layout} {slot : Slot} {i j : Nat}
variable {rs : List Record} {s : Slots} {store : Store}

theorem ordinary (path : w.Link kept i j) (types : Kinds w) (before : Physical w s store) :
    Carries path.parent.ty s[i]? (store (w.addr path.parent.place)) :=
  (before.cells i _ path.from_).exact_ (by rw [path.valid.1]; exact Flow.unsigned (types _ _ _ path.into path.decl))

theorem incoming [Resources] (path : w.Link kept i j) (pos : w.args[j]? = some i)
    (types : Kinds w) (args : FrameOccupancy.Composition.Inputs rs w.decl (gatherArgs s w.args))
    (before : Physical w s store) : copied w store j = store (w.addr path.parent.place) := by
  obtain ⟨bits, cell, meaning⟩ := ordinary path types before
  have same := path.valid.1
  simp only [copied, Vive.C.Floating.WorkerCall.transferred, path.valid.2.1, path.into, guard, Option.bind_some]
  cases pointer : w.site.borrowed j path.child
  · obtain ⟨v, found, shape⟩ := args.stored _ _ path.decl (path.valid.2.2.1 pointer).1
    obtain ⟨n,payload⟩ := Group.encodable shape (types _ _ _ path.into path.decl)
    rw [CallInventory.value_eq_join, actuals_slot pos (before.inside path.from_)] at found
    obtain ⟨ty,rfl⟩ := meaning v n (Option.join_eq_some.mp found) payload
    have fits := Flow.fits_native (t:=path.parent.ty) (v:=v) (representation_fits payload)
    rw [←ty] at fits
    simp [if_pos path.valid.2.2.2.2,Actual.pass, pointer, cell, guard, ← same, Renderer.convert_id fits]
  · simp [if_pos path.valid.2.2.2.2,Actual.pass, pointer, cell, same, guard]

theorem transferred [Resources] (h : w.Connected kept) (types : Kinds w)
    (args : FrameOccupancy.Composition.Inputs rs w.decl (gatherArgs s w.args)) (before : Physical w s store) :
    Cells w.params (gatherArgs s w.args) (copied w store) := by
  intro j v param
  obtain ⟨i,pos,⟨path⟩⟩ := Layout.route_at h (List.getElem?_eq_some_iff.mp param).1
  cases Option.some.inj (path.into.symm.trans param)
  rw [actuals_slot pos (before.inside path.from_),incoming path pos types args before,← path.valid.1]
  exact ordinary path types before

theorem available (copied : Cells w.params args (copied w store)) :
    ∀ j ∈ List.range w.params.length, (w.site.transferred w.params w.addr store j).isSome := by
  intro j hi
  obtain ⟨_,cell,_⟩ := copied _ _ (getElem?_pos w.params j (List.mem_range.mp hi))
  rw [show w.site.transferred w.params w.addr store j = some _ from cell]
  rfl

end ViveProofs.Renderer.Floating.Wiring
