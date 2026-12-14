-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Starts.Plan

namespace Vive.Core.Reference.Library.PackedKey.Starts
open Adapter

abbrev Slot := Symbol F Part
private def num (f : F) : Slot := .word f.asNumber
def key (b : Bool) : Slot := .object (.ref (.tuple [.atom b,.word (.ref (.var (.size b)))]))
def row (v : Slot) : Template F Part := #[key false,key true,v]
def mid (v : F) : Flow.Site (Template F Part) Nat :=
  let f := (Template.privateSlots 23).set! 0 (key false) |>.set! 1 (key true) |>.set! 2 .vacant
    |>.set! 3 (num n) |>.set! 5 (num count) |>.set! 8 (num v)
  ⟨8,f,0⟩

def site : Phase → Flow.Site (Template F Part) Nat
  | .open_ _ => ⟨0,(row .vacant).enter 20,0⟩
  | _ => mid i

def stop (yes : Bool) : Flow.Target (Template F Part) Nat :=
  .done ⟨true,row (.word (.lit (if yes then 1 else 0))),0⟩
def target : Phase → Flow.Target (Template F Part) Nat
  | .open_ true => .more (mid 0)
  | .test true => .more (mid (i+1))
  | .aligned => stop true
  | .part b => stop b
  | _ => stop false
def scheme : Flow.Scheme Given F Part where
  world := world
  site s := site s.out
  result _ r := ⟨true,r.val.x.args (word r.val.x.reply),r.val.x.mem⟩
  potential _ r := if r.val.begin_ then r.val.x.count+2 else r.val.x.count-r.val.i+1
  target s := target s.out

def node (c : Cursor) : Sigma Given := ⟨Formula.choose tree env c,⟨c,rfl⟩⟩
abbrev values (c : Cursor) := Formula.adapt (env c)
theorem state (c : Cursor) : scheme.invariant.state (node c)=(site (route c)).eval (values c) := by
  have eq := pick (show Given (Formula.choose tree env c) from ⟨c,rfl⟩)
  change (site (Formula.choose tree env c).out).eval (values c)=_
  rw [eq]

theorem progress (c : Cursor) (h : c.begin_=false) :
    scheme.invariant.state (node c)=(mid i).eval (values c) := by
  rw [state,route,h]
  simp only [Bool.false_eq_true,↓reduceIte]
  split
  · rfl
  · split <;>rfl

private def view (x : Input) (v : UInt64) (s : Slots) : Flow.Site Slots Memory :=
  let f := (savedSlots 23 s).set! 0 (some (ContentKey.view x.key)) |>.set! 1 (some (ContentKey.view x.needle))
    |>.set! 2 none |>.set! 3 (word x.needle.size) |>.set! 5 (word x.count.toUInt64) |>.set! 8 (word v)
  ⟨8,f,x.mem⟩
theorem render (c : Cursor) (v : F) (s : Slots) :
    (mid v).eval ((values c).withSaved s)=view c.x (eval c v) s := by
  have word_ (w : F) : ((values c).withSaved s).value (num w)=word (eval c w) := by
    exact congrArg word (Formula.asNumber_eq (env c) w)
  simp only [Flow.Site.eval,mid,Env.put,Env.privateSlots,word_,groups];rfl
theorem renderAt (c : Cursor) : (mid i).eval (values c)=view c.x c.i.toUInt64 c.saved :=
  render c i c.saved
end Vive.Core.Reference.Library.PackedKey.Starts
