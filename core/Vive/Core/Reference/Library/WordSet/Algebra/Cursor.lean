-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Algebra.Backing
import Vive.Core.Reference.Library.WordSet.Algebra.Edges
import Vive.Core.Reference.Library.WordSet.Relation.Model

/-! Membership tests compare contents. The traversal returns actual
    residents of the active set, in its physical slot order. -/
namespace Vive.Core.Reference.Library.WordSet.Algebra
open WordDeque (Resident)
def Mode.both : Mode → Bool
  | .union | .symmetric => true
  | _ => false
def Mode.accept (k : Mode) (present : Bool) := match k with
  | .union => true | .intersection => present | _ => !present

structure Cursor (K : Type) [Key K] [QueryKey K] [DecidableEq K] extends Relation.Pair K where
  mode : Mode
  pos : Nat
  bound : pos≤left.top

namespace Cursor
variable {K : Type} [Key K] [QueryKey K] [DecidableEq K]
def begin_ (p : Relation.Pair K) (k : Mode) : Cursor K := ⟨p,k,0,Nat.zero_le _⟩
def turn (x : Cursor K) := begin_ x.toPair.swap .right
def rest (x : Cursor K) := x.left.slots.drop x.pos
def hit (x : Cursor K) := SetScan.first x.rest
def live (x : Cursor K) := x.hit.2.isSome
def item (x : Cursor K) := x.hit.2.getD default
def stop (x : Cursor K) := x.pos+x.hit.1
def query (x : Cursor K) : Request K := ⟨x.right,x.rightOK,x.item,x.mem,x.policy⟩
def accepts (x : Cursor K) (k : K) := x.mode.accept (Relation.includes x.right k)
def pending (x : Cursor K) :=
  let tail := if x.mode.both then x.right.items.filter (fun k => !(Relation.includes x.left k)) else []
  (values x.rest).filter x.accepts ++ tail
def inputs (x : Cursor K) := if x.mode=.right then (x.right,x.left) else (x.left,x.right)
def extent (x : Cursor K) := x.left.top-x.pos+(if x.mode.both then x.right.top+1 else 0)
def cost (x : Cursor K) := x.hit.1+(if x.live && x.mode != .union then x.query.work else 0)
def source (x : Cursor K) : SetScan.Request := ⟨x.left.physical x.src,x.pos.toUInt64,x.mem,x.policy⟩
def token (x : Cursor K) := x.mode.pack (x.source.t.cursor x.source.start) x.right.owner
def output (x : Cursor K) := x.mode.pack x.source.visit.output x.right.owner

theorem inside (x : Cursor K) : x.stop≤x.left.top := by
  have low := x.bound
  have n := SetScan.bounded x.rest
  change x.hit.1≤(x.left.slots.drop x.pos).length at n
  rw [List.length_drop] at n
  change x.hit.1≤x.left.top-x.pos at n
  unfold stop;omega
def advance (x : Cursor K) : Cursor K := {x with pos:=x.stop,bound:=x.inside}
theorem present {x : Cursor K} (h : x.live) : x.hit.2=some x.item := by
  simp only [live,item] at *;cases e:x.hit.2 <;> simp_all
theorem absent {x : Cursor K} (h : ¬x.live) : x.hit.2=none := by simpa [live] using h
theorem position (x : Cursor K) : x.source.at_=x.pos :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt x.bound (Nat.lt_of_le_of_lt x.src.extent (cap_fit x.src.fits)))
theorem physical (x : Cursor K) : x.source.hit=(x.hit.1,x.hit.2.map Resident.value) := by
  unfold SetScan.Request.hit SetScan.Request.rest
  rw [position]
  change SetScan.first ((x.left.slots.map (Option.map Resident.value)).drop x.pos)=_
  rw [←List.map_drop,SetScan.mapped];rfl
theorem next (x : Cursor K) : x.source.stop=x.stop := by rw [SetScan.Request.stop,position,physical];rfl
theorem suffix (x : Cursor K) : values x.rest=x.hit.2.toList++values x.advance.rest := by
  have eq : x.advance.rest=x.rest.drop x.hit.1 := by rw [rest,rest,List.drop_drop];rfl
  rw [eq];exact SetScan.emitted x.rest
theorem missing {x : Cursor K} (h : ¬x.live) : values x.rest=[] := by
  have no := (SetScan.resident x.rest).symm.trans (absent h)
  change (values x.rest).head?=none at no
  cases e:values x.rest <;> simp_all
theorem leaves {x : Cursor K} (h : x.live) :
    x.pending=if x.accepts x.item then x.item::x.advance.pending else x.advance.pending := by
  unfold pending
  rw [suffix x,present h]
  change (x.item::values x.advance.rest).filter x.accepts ++ _=_
  rw [List.filter_cons];split <;> rfl
theorem boundary {x : Cursor K} (h : ¬x.live) :
    x.pending=if x.mode.both then x.turn.pending else [] := by
  unfold pending
  rw [missing h];split
  · have e : x.turn.accepts=(fun k => !(Relation.includes x.left k)) := by
      funext k;change Mode.right.accept (Relation.includes x.left k)=_
      cases Relation.includes x.left k <;> rfl
    rw [e];simp [turn,begin_,Relation.Pair.swap,rest,Table.items,Mode.both]
  · rfl
end Cursor
end Vive.Core.Reference.Library.WordSet.Algebra
