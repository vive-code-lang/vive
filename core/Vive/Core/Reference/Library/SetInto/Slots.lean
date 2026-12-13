-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetInto.Model
import Vive.Core.Reference.Library.Adapter.Structure

namespace Vive.Core.Reference.Library.SetInto
open Adapter
inductive Mark where | start | index | next | stop | len | width | mask | top | free | initial deriving DecidableEq
inductive Data where | full | row | after | dir | key | reset | blank deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Frame := Structured Mark Data
abbrev Slot := Symbol Mark Part
def num (m : Mark) : Part := .word (.ref m)
def reg (m : Mark) : Slot := .word (.ref m)
def obj (d : Data) : Slot := .object (.atom d)
def setPart : Part := .tuple [.atom .full,.atom .dir,num .mask,num .top,num .free]
def owner : Slot := .object setPart
def token (row_ : Data) (pos : Part) : Part := .tuple [.atom row_,pos]
def drain (it : Part) (n : Mark) : Part := .tuple [it,.atom .dir,num .mask,num n]
def current := token .row (num .start)
def advanced := token .after (num .stop)
def fresh := token .full (.word (.lit 0))
def frame (it : Part) (key_ : Slot) : Frame := #[.object it,key_]
def values (x : Request) (i : Nat) (s : Slots) (cleared := x.dir) : Env Mark Data where
  scalar
    | .start => x.past.toUInt64 | .index => (x.past+i).toUInt64
    | .next => (x.past+i+1).toUInt64 | .stop => x.advance.past.toUInt64
    | .len => x.len.toUInt64 | .width => x.rest.length.toUInt64
    | .mask => x.mask | .top => x.top | .free => x.free | .initial => x.initial
  object
    | .full => Sparse.entry 0 x.rest | .row => x.row | .after => x.advance.row
    | .blank => Sparse.blank (x.past+x.rest.length)
    | .dir => x.dir | .key => x.item | .reset => cleared
  policy := x.policy
  memory
    | 1 => Reference.release x.dir x.mem
    | 2 => x.release
    | 3 => Reference.release x.owner x.mem
    | 4 => Sparse.dispose x.rest x.mem
    | _ => x.mem
  units := 0
  saved := s

theorem Request.index_fit (x : Request) (live : x.live) (h : i≤x.gap) : x.past+i<UInt64.size := by
  have l : x.hit.1 ≤ x.rest.length := SetScan.bounded x.rest
  have := (x.pieces live).2
  have := x.fits
  omega
theorem Request.take (x : Request) (live : x.live)
    (src : liveAt f r = .ok x.row) (pos : readArg f a = .ok (x.past+x.gap).toUInt64) :
    runOp p f m (.stake r a j) = .ok ⟨true,(f.set! r x.advance.row).set! j x.item,m⟩ := by
  obtain ⟨pieces,n⟩ := x.pieces live
  have at_ : (Sparse.cells x.past x.rest)[x.past+x.gap]?=some (some x.item) := by
    rw [pieces];exact Sparse.inspect ..
  have moved : (Sparse.cells x.past x.rest).set! (x.past+x.gap) none=
      Sparse.cells x.advance.past x.advance.rest := by
    rw [pieces,Sparse.clear]
    have e : x.advance.past=x.past+x.gap+1 := by change x.past+x.hit.1=_;rw [n];omega
    rw [e]
  have len : Sparse.count x.rest - 1 = Sparse.count x.advance.rest := by
    change x.len-1=x.advance.len
    rw [x.step live];omega
  simp only [runOp,readIndexed,src,row,Sparse.entry,pos,UInt64.toNat_ofNat_of_lt' (x.index_fit live (Nat.le_refl _)),
    at_,moved,len,bind,Except.bind,pure,Except.pure];rfl
theorem Request.skip (x : Request) (live : x.live) (hole : i<x.gap)
    (src : liveAt f r=.ok x.row) (pos : readArg f a=.ok (x.past+i).toUInt64) :
    runOp p f m (.stake r a j)=.ok ⟨false,f,m⟩ := by
  have at_ : (Sparse.cells x.past x.rest)[x.past+i]?=some none := by
    rw [(x.pieces live).1];exact Sparse.before _ _ _ (by omega)
  simp only [runOp,readIndexed,src,row,Sparse.entry,pos,UInt64.toNat_ofNat_of_lt' (x.index_fit live (Nat.le_of_lt hole)),
    at_,bind,Except.bind,pure,Except.pure];rfl
end Vive.Core.Reference.Library.SetInto
