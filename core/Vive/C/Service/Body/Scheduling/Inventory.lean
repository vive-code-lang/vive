-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Storage

/-!
# Roots of sibling storage

An active invocation retains its caller chain, argument locations,
automatics and hidden rows. A nested join retains its parked parent.
The right child receives objects captured before pthread creation;
the left must evaluate its operands as it starts.
-/
namespace Vive.C.Service.Body.Scheduling

namespace Inventory
open C.Storage (Location)
open Mapped.Body (Vars)

def frame (f : Frame) : List Place :=
  (f.refs.toList.filterMap (physical ·.2.addr.base)) ++
  (List.range' f.base (f.endCell-f.base)).map Place.cell ++ f.banks.map Place.row

/-- Fold the reference map directly. Its roots keep the map's order
    and precede the automatic cells and bank rows. -/
private def collectFrame (f : Frame) : List Place :=
  let refs := f.refs.fold (fun roots _ loc => (physical loc.addr.base).elim roots (· :: roots)) []
  refs.reverseAux ((List.range' f.base (f.endCell-f.base)).map Place.cell ++ f.banks.map Place.row)

private theorem collected (entries : List (Nat × Location)) (roots tail : List Place) :
    (entries.foldl (fun out row => (physical row.2.addr.base).elim out (· :: out)) roots).reverseAux tail =
    roots.reverse ++ entries.filterMap (physical ·.2.addr.base) ++ tail := by
  induction entries generalizing roots with
  | nil => simp
  | cons entry rest ih =>
    rw [List.foldl_cons,ih]
    cases found : physical entry.2.addr.base <;> simp [found,List.append_assoc]

@[csimp] private theorem frame_eq : frame = collectFrame := by
  funext f
  simp only [frame,collectFrame,Std.HashMap.fold_eq_foldl_toList,collected,
    List.reverse_nil,List.nil_append,List.append_assoc]

theorem indirect {f : Frame} (h : f.at? slot = some l) (eq : physical l.addr.base = some p) : p ∈ frame f := by
  have in_ : (slot,l) ∈ f.refs.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(slot,l),in_,eq⟩))

theorem bank {f : Frame} (h : i ∈ f.banks) : Place.row i ∈ frame f :=
  List.mem_append_right _ (List.mem_map.mpr ⟨i,h,rfl⟩)

def thread (t : Thread) := frame t.frame ++ t.callers.flatMap fun k => frame k.frame

def passed : Passing → List Place
  | .address l => (physical l.addr.base).toList
  | .value d => roots d
  | .argument (.number _) => []
  | .argument (.pointer l) => (physical l.addr.base).toList
  | .argument (.object _ bytes) => pointers bytes

def held (x : Captured) :=
  x.args.flatMap passed ++ ((x.banks.getD []).take x.args.length).map Place.row

private def slot (f : Frame) (i : Nat) := ((f.at? i).bind (physical ·.addr.base)).toList

private def addressOf (f : Frame) (x : Scalar.Place) :=
  match (f.vars : Vars).id? x with
  | some i => slot f i
  | none => match x with
    | .field base _ => ((f.vars : Vars).id? base).elim [] (slot f)
    | _ => []

private def scalar (f : Frame) : Scalar.Expr → List Place
  | .load (.outer p) => addressOf f p
  | .load (.temp _) | .literal .. => []
  | .index _ a | .cast _ a | .unary _ a | .compileTime a | .unpredictable a
  | .builtinCount _ a | .wordCount _ a => scalar f a
  | .binary _ a b | .andAlso a b | .orElse a b | .elementwise _ a b
  | .wordExtreme _ a b | .wordLanes _ _ a b => scalar f a ++ scalar f b
  | .cond a b c | .wordSelect a b c => scalar f a ++ scalar f b ++ scalar f c

private def read (parent : Active) : Actual → Option (List Place)
  | .reference _ => some []
  | .read i => some (slot parent.frame i)
  | .value e => some (scalar parent.frame e)
  | .projected e => do
    let ctx := Objects.context false parent.frame
    let (_,_,log) ← (ctx.val (Storage.evaluate ctx e)).run (parent.world,{})
    return log.history.filterMap (physical ·.base)

def task : Task → List Place
  | .active t _ | .part t _ | .blocked t _ _ => thread t
  | .joined s l r => thread s.parent ++ s.right.elim [] held ++ task l ++ task r
  | .done .. | .queued | .exit .. => []

/-- A queued child owns its captured pointer arguments before it has
    an activation. Pending evaluation in the parent also reads storage. -/
def side (w : World) (s : Scope) (right : Bool) : Task → Option (List Place)
  | .queued => do
    if right then
      if let some x := s.right then return held x
    let parent := s.parent.activate w
    let arm := if right then s.site.right else s.site.left
    let input ← capture parent arm.call
    let reads ← arm.call.args.mapM (read parent)
    return reads.flatten ++ held input
  | t => some (task t)

theorem subset (h : side w s right t = some xs) : ∀ i ∈ task t, i ∈ xs := by
  cases t <;> simp_all [side,task]

end Inventory

end Vive.C.Service.Body.Scheduling
