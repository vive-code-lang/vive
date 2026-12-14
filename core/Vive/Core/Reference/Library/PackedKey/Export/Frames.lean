-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Export.Window

namespace Vive.Core.Reference.Library.PackedKey.Export
open Adapter

def mid (v : F) (m : Nat) : Flow.Site (Template F Part) Nat :=
  let f := (Template.privateSlots 29).set! 0 key |>.set! 1 (span .dst) |>.set! 2 (num offset) |>.set! 3 (num n)
    |>.set! 5 (span .target) |>.set! 6 (num groups) |>.set! 9 (num v)
  ⟨6,f,m⟩
def site : Phase → Flow.Site (Template F Part) Nat
  | .enter .. => ⟨0,row.enter 25,0⟩
  | _ => mid i 0

def target : Phase → Flow.Target (Template F Part) Nat
  | .enter true true => .more (mid 0 0)
  | .enter .. => .done ⟨false,row,0⟩
  | .full => .more (mid (i+1) 8)
  | .tail t => .done ⟨true,row,t.val⟩
def scheme : Flow.Scheme Given F Part where
  world := world
  site := site
  result _ r := ⟨decide r.val.x.valid,r.val.x.args,r.val.x.result⟩
  potential _ r := if r.val.start then r.val.x.groups+2 else r.val.x.groups-r.val.i+1
  target := target

theorem progress (c : Cursor) (h : c.start=false) :
    scheme.invariant.state (node c)=(mid i 0).eval (values c) := by
  change (site (route c)).eval (values c)=_
  rw [route,h];simp only [Bool.false_eq_true,↓reduceIte];split <;>rfl

private def view (x : Request) (v : UInt64) (m : Nat) (s : Slots) : Flow.Site Slots Memory :=
  let f := (savedSlots 29 s).set! 0 (some (ContentKey.view x.k)) |>.set! 1 (Bytes.view x.dst)
    |>.set! 2 (word x.offset) |>.set! 3 (word x.count) |>.set! 5 (Bytes.view x.target)
    |>.set! 6 (word x.groups.toUInt64) |>.set! 9 (word v)
  ⟨6,f,x.after m⟩
theorem render (c : Cursor) (v : F) (m : Nat) (s : Slots) :
    (mid v m).eval ((values c).withSaved s)=view c.x (eval c v) (8*c.i+m) s := by
  have number (w : F) : ((values c).withSaved s).value (num w)=word (eval c w) :=
    congrArg word (Formula.asNumber_eq (env c) w)
  simp only [Flow.Site.eval,mid,Env.put,Env.privateSlots,number,count];rfl
theorem renderAt (c : Cursor) : (mid i 0).eval (values c)=view c.x c.i.toUInt64 (8*c.i) c.saved :=
  render c i 0 c.saved

end Vive.Core.Reference.Library.PackedKey.Export
