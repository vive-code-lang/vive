-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Ascii.Plan

namespace Vive.Core.Reference.Library.PackedKey.Ascii
open Adapter

abbrev Slot := Symbol F Part
def num (u : F) : Slot := .word u.asNumber
private def key : Slot := .object (.ref (.tuple [.atom (),.word (.ref size)]))
private def data : Slot := .object (.ref (.atom ()))
def row (u : Slot) : Template F Part := #[key,num lo,num hi,u]
def mid (v m : F) : Flow.Site (Template F Part) Nat :=
  let f := (Template.privateSlots 29).set! 0 key |>.set! 1 (num lo) |>.set! 2 (num hi) |>.set! 3 .vacant
    |>.set! 4 data |>.set! 6 (num all) |>.set! 7 (num m) |>.set! 10 (num end_) |>.set! 11 (num v)
  ⟨10,f,0⟩

def site : Phase → Flow.Site (Template F Part) Nat
  | .enter _ => ⟨0,(row .vacant).enter 25,0⟩
  | _ => mid i current

def stop (value : F) : Flow.Target (Template F Part) Nat := .done ⟨true,row (num value),0⟩
def target : Phase → Flow.Target (Template F Part) Nat
  | .enter true => .more (mid (lo >>> 3) initial)
  | .enter false => .done ⟨false,row .vacant,0⟩
  | .group => .more (mid (step 4) all)
  | .one _ => .more (mid (step 1) all)
  | .marked _ clamp => stop (if clamp then hi else cand)
  | .end_ => stop hi
def scheme : Flow.Scheme Given F Part where
  world := world
  site s := site s.out
  result _ r := ⟨r.val.x.spec.ok,r.val.x.spec.out,r.val.x.mem⟩
  potential _ r := if r.val.begin_ then r.val.x.end_-r.val.x.first+2 else r.val.x.end_-r.val.i+1
  target s := target s.out

def node (c : Cursor) : Sigma Given := ⟨Formula.choose tree env c,⟨c,rfl⟩⟩
abbrev values (c : Cursor) := Formula.adapt (env c)
theorem state (c : Cursor) : scheme.invariant.state (node c)=(site (route c)).eval (values c) := by
  have eq := pick (show Given (Formula.choose tree env c) from ⟨c,rfl⟩)
  change (site (Formula.choose tree env c).out).eval (values c)=_
  rw [eq]

theorem progress (c : Cursor) (h : c.begin_=false) :
    scheme.invariant.state (node c)=(mid i current).eval (values c) := by
  have eq (wide) : site (cell c wide)=mid i current := by unfold cell;split <;>rfl
  rw [state,route,h]
  simp only [Bool.false_eq_true,↓reduceIte]
  split
  · split
    · split <;>first | rfl | rw [eq]
    · rw [eq]
  · rfl

private def view (x : Input) (v m : UInt64) (s : Slots) : Flow.Site Slots Memory :=
  let f := (savedSlots 29 s).set! 0 (some (ContentKey.view x.k)) |>.set! 1 (word x.i) |>.set! 2 (word x.limit)
    |>.set! 3 none |>.set! 4 (some (.reference x.k.data.owner)) |>.set! 6 (word high)
    |>.set! 7 (word m) |>.set! 10 (word x.end_.toUInt64) |>.set! 11 (word v)
  ⟨10,f,x.mem⟩
theorem number (c : Cursor) (s : Slots) (w : F) : ((values c).withSaved s).value (num w)=word (eval c w) :=
  congrArg word (Formula.asNumber_eq (env c) w)
theorem render (c : Cursor) (v m : F) (s : Slots) :
    (mid v m).eval ((values c).withSaved s)=view c.x (eval c v) (eval c m) s := by
  simp only [Flow.Site.eval,mid,Env.put,Env.privateSlots,number];rfl
theorem renderAt (c : Cursor) :
    (mid i current).eval (values c)=view c.x c.i.toUInt64 (mask (c.x.skip c.i)) c.saved :=
  render c i current c.saved
end Vive.Core.Reference.Library.PackedKey.Ascii
