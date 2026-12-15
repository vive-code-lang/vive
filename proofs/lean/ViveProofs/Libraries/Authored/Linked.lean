-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Collection.Methods.Linked

/-! Bind the public linked-list operations to their actual selected
    procedures. Calls may alternate ends and continue beyond
    exhaustion. A reservation may be retried after a partial charge. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core Reference.Library.Collection

namespace Linked
open Reference.Library.Collection.Linked
variable {lib : Inventory files}
def stepName (b : Bool) := if b then "list_iter_next_back" else "list_iter_next"
structure Navigation (lib : Inventory files) (ty : Ty) where
  enter : Worker lib "list_cursor" [ty] (.ofCounted Methods.Linked.enter)
  move : Worker lib "list_cursor_step" [ty] (.ofCounted Methods.Linked.move)
  peek : Worker lib "list_cursor_current" [ty] (.ofCounted Methods.Linked.peek)
  leave : Worker lib "list_cursor_close" [ty] (.ofCounted Methods.Linked.leave)

def navigate (lib : Inventory files) (ty : Ty) : Result (Navigation lib ty) := do
  return ⟨← Worker.read lib _ [ty] _,← Worker.read lib _ [ty] _,← Worker.read lib _ [ty] _,← Worker.read lib _ [ty] _⟩
namespace Navigation
def path (c : Cursor.Point) : List UInt64 → Cursor.Point
  | [] => c | d::dirs => path (Cursor.Move.mk c d).next dirs
def traverses (w : Navigation lib ty) (c : Cursor.Point) : List UInt64 → Prop
  | [] => w.peek.runs (Cursor.peek c)
  | d::ds =>
    let move := Cursor.Move.mk c d
    w.peek.runs (Cursor.peek c) ∧ w.move.runs (Cursor.step move) ∧ w.traverses move.next ds
theorem walk (w : Navigation lib ty) (c : Cursor.Point) (ds : List UInt64) :
    w.traverses c ds ∧ (path c ds).toState=c.toState := by
  induction ds generalizing c with
  | nil => exact ⟨w.peek.executes c,rfl⟩
  | cons d ds ih =>
    obtain ⟨h,s⟩ := ih (Cursor.Move.mk c d).next
    exact ⟨⟨w.peek.executes c,w.move.executes _,h⟩,s⟩
theorem roundTrip (w : Navigation lib ty) (r : Cursor.Start) (ds : List UInt64) :
    let out := path r.point ds
    w.enter.runs (Cursor.enter r) ∧ w.traverses r.point ds ∧
      w.leave.runs (Cursor.leave out) ∧ out.toState=r.toState := by
  obtain ⟨h,s⟩ := w.walk r.point ds
  exact ⟨w.enter.executes _,h,w.leave.executes _,s⟩
end Navigation

structure Family (lib : Inventory files) (ty : Ty) where
  create : Worker lib "list_iter" [ty] (.ofCounted Methods.Linked.create)
  step : (b : Bool) → Worker lib (stepName b) [ty] (.ofCounted (Methods.Linked.next b))
  size : Worker lib "list_iter_len" [ty] (.ofCounted Methods.Linked.measure)
  reserve : Worker lib "list_reserve" [ty] (.ofCounted Methods.Linked.reserve)
  navigation : Navigation lib ty
def certify (lib : Inventory files) (ty : Ty) : Result (Family lib ty) := do
  let start ← Worker.read lib _ [ty] _
  let next ← Worker.both (fun b => Worker.read lib (stepName b) [ty] (.ofCounted (Methods.Linked.next b)))
  let cost ← Worker.read lib _ [ty] _
  let reserve ← Worker.read lib _ [ty] _
  return ⟨start,next,cost,reserve,← navigate lib ty⟩

variable (w : Family lib ty)
def Family.runs (w : Family lib ty) (back : Bool) := (w.step back).runs
def Family.traverses (w : Family lib ty) (r : Full) (bs : List Bool) :=
  let u := start r
  let final := ended u bs
  w.create.runs r.start ∧
  Replay r.toState w.runs u.token bs final (visits r.items bs) ∧
  w.size.runs (Reference.Library.Collection.Linked.size r.toState final (r.items.length-bs.length))
theorem Family.traversal (r : Full) (bs : List Bool) : w.traverses r bs := by
  let u := start r
  refine ⟨w.create.executes r,walk w.runs (fun b => (w.step b).executes) u bs,?_⟩
  have run := w.size.executes (finish u bs)
  change w.size.runs (Window.size (finish u bs)) at run
  simp only [Window.size,finish_state,finish_items,fewer] at run
  exact run
theorem Family.complete (r : Full) (bs : List Bool) (enough : r.items.length≤bs.length) :
    w.traverses r bs ∧ (taken r.items bs).Perm r.items ∧ ((taken r.items bs).map Node.id).Nodup :=
  ⟨w.traversal r bs,exhausted enough,((exhausted enough).map Node.id).nodup_iff.mpr r.represents.distinct⟩
def following (r : Reserve.Request) (h : r.arena.Represents xs) : Full :=
  ⟨(Reserve.after r).state,xs,Reserve.preserves r h⟩
theorem Family.afterReserve (r : Reserve.Request) (h : r.arena.Represents xs) (dirs : List Bool) :
    w.reserve.runs (Reserve.spec r) ∧ w.traverses (following r h) dirs :=
  ⟨w.reserve.executes _,w.traversal _ _⟩
theorem Family.retry (r : Reserve.Request) (failure : Reserve.Transient r) :
    w.reserve.runs (Reserve.packet r ⟨false,(Reserve.retry r).toState⟩) ∧
    w.reserve.runs (Reserve.packet (Reserve.retry r) ⟨true,Reserve.settled r⟩) := by
  rw [←Reserve.trace failure,←Reserve.restored failure]
  exact ⟨w.reserve.executes _,w.reserve.executes _⟩
end Linked

end ViveProofs.Libraries.Authored
