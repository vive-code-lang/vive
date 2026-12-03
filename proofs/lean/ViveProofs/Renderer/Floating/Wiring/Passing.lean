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
  indexed : w.Indexed
  size : s.size = w.vars.length
  cells : Cells w.vars s store

theorem Physical.inside (p : Physical w s store) {i : Nat} (v : w.vars[i]? = some x) : i < s.size :=
  p.size.symm ▸ (List.getElem?_eq_some_iff.mp v).1

def Kinds (w : Layout) := ∀ (j : Nat) v a, w.params[j]? = some v → w.decl.args[j]? = some a →
  Native.FloatingC.Workers.storage a.ty = some v.ty

abbrev copied (w : Layout) (s : Store) := w.site.transferred w.params w.addr s

variable {w : Layout} {slot : Slot} {i j : Nat}
variable {rs : List Record} {s : Slots} {store : Store}

theorem incoming [Resources] (path : w.Link kept i j) (pos : w.args[j]? = some i)
    (types : Kinds w) (args : FrameOccupancy.Composition.Inputs rs w.decl (actuals s w.args))
    (before : Physical w s store) : copied w store j = store i := by
  obtain ⟨bits, cell, meaning⟩ := before.cells i _ path.from_
  have dest := before.indexed _ _ path.from_
  have same := path.valid.1
  simp only [copied, Invocation.transferred, path.valid.2.1, path.into, Option.bind_some]
  cases pointer : path.child.pointer
  · obtain ⟨v, found, shape⟩ := args.stored _ _ path.decl (path.valid.2.2.1 pointer).1
    obtain ⟨n,payload⟩ := Group.encodable shape (types _ _ _ path.into path.decl)
    rw [CallInventory.value_eq_join, actuals_slot pos (before.inside path.from_)] at found
    obtain ⟨ty,rfl⟩ := meaning v n (Option.join_eq_some.mp found) payload
    have fits := representation_fits payload
    simp [Actual.pass, pointer, dest, cell, guard, ← same, ty, Renderer.convert_id fits]
  · simp [Actual.pass, pointer, dest, cell, same, guard]

theorem transferred [Resources] (h : w.Connected kept) (types : Kinds w)
    (args : FrameOccupancy.Composition.Inputs rs w.decl (actuals s w.args)) (before : Physical w s store) :
    Cells w.params (actuals s w.args) (copied w store) := by
  intro j v param
  obtain ⟨i,pos,⟨path⟩⟩ := Layout.route_at h (List.getElem?_eq_some_iff.mp param).1
  cases Option.some.inj (path.into.symm.trans param)
  rw [actuals_slot pos (before.inside path.from_),incoming path pos types args before,← path.valid.1]
  exact before.cells i _ path.from_

theorem available (copied : Cells w.params args (copied w store)) :
    ∀ j ∈ List.range w.params.length, (w.site.transferred w.params w.addr store j).isSome := by
  intro j hi
  obtain ⟨_,cell,_⟩ := copied _ _ (getElem?_pos w.params j (List.mem_range.mp hi))
  rw [show w.site.transferred w.params w.addr store j = some _ from cell]
  rfl

end ViveProofs.Renderer.Floating.Wiring
