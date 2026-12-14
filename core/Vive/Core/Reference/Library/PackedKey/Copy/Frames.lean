-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Copy.Route

namespace Vive.Core.Reference.Library.PackedKey.Copy
open Adapter
abbrev Frame := Template F Part
def num (f : F) : Slot := .word f.asNumber
def store (s : Store) : Slot := .object (.atom s)
def owner : Slot := .object (.ref (.atom .source))
def dest (s : Store) : Slot := .object (.tuple [.atom s,.word (.ref (var .dst))])
def src : Slot := .object (.ref (.tuple [.atom .source,.word (.ref (var .src))]))
def row (s : Store) : Frame := #[dest s,src,num at_,num start,num n]

def base (s : Store) (limit_ h : F) : Frame :=
  (Template.privateSlots 57).set! 0 .vacant |>.set! 1 src |>.set! 2 (num at_) |>.set! 3 (num start)
    |>.set! 4 (num n) |>.set! 5 owner |>.set! 9 (store s) |>.set! 10 (num (var .dst))
    |>.set! 12 (num limit_) |>.set! 14 (num h) |>.set! 55 .vacant |>.set! 56 (num 0)
def packed (s : Store) (read_ size_ left : F) :=
  (base s (var .limit) (var .head)).set! 21 (num read_) |>.set! 22 (num size_) |>.set! 24 (num left)
def ready (s : Store) (a b k : F) :=
  (packed s (var .read) (var .groups) (var .tail)).set! 29 (num a) |>.set! 30 (num b) |>.set! 32 (num k)
def fixed (s : Store) := ready s (var .source) (var .target) (var .amount)
def loop (shift_ : Bool) (f : Frame) (carry pos : F) : Flow.Site Frame Nat :=
  if shift_ then ⟨46,(f.set! 34 (num carry)).set! 37 (num pos),0⟩ else ⟨63,f.set! 48 (num pos),0⟩
def site : Phase → Flow.Site Frame Nat
  | .refuse | .head .. => ⟨0,(row .dest).enter 52,0⟩
  | .plan _=>⟨22,base .here (var .limit) (var .head),0⟩
  | .setup _=>⟨36,packed .here (var .read) (var .groups) (var .tail),0⟩
  | .each shift_ _=>loop shift_ (fixed .here) (var .left) j
  | .tail _=>⟨71,fixed .here,0⟩

def target : Phase → Flow.Target Frame Nat
  | .refuse=>.done ⟨false,row .dest,0⟩
  | .head short has=>.more ⟨22,base (if has then .front else .dest) limit (head short),0⟩
  | .plan pad=>.more ⟨36,packed .here read (groups pad) (tail pad),0⟩
  | .setup shift_=>.more (loop shift_ (ready .here readSlot putSlot amount) (var .left) 0)
  | .each shift_ true=>.more (loop shift_ (fixed .after) (var .right) (j+1))
  | .each _ false=>.more ⟨71,fixed .here,0⟩
  | .tail has=>.done ⟨true,row (if has then .result else .here),0⟩

def potential (c : Cursor) : Nat := match c.stage with
  | .enter=>c.x.groups+5 | .plan=>c.x.groups+4 | .setup=>c.x.groups+3
  | .each=>c.x.groups-c.j+2 | .finish=>1
def scheme : Flow.Scheme Given F Part where
  world:=world
  site s:=site s.out
  result _ r:=⟨decide r.val.x.valid,r.val.x.args r.val.x.result,r.val.x.mem⟩
  potential _ r:=potential r.val
  target s:=target s.out
theorem state (c : Cursor) : scheme.invariant.state (node c)=(site (route c)).eval (values c) := by
  change (site (Formula.choose tree env c).out).eval (values c)=_
  rw [pick (show Given (Formula.choose tree env c) from ⟨c,rfl⟩)]
end Vive.Core.Reference.Library.PackedKey.Copy
