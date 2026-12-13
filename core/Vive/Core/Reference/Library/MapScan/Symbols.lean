-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapScan.Mask
import Vive.Core.Reference.Library.Adapter.Structure

namespace Vive.Core.Reference.Library.MapScan
open Adapter

def Request.pair (x : Request) := x.hit.getD ⟨0,.word 0,.word 0⟩
inductive Mark where | start | cap | pos | next | mask | hash
  | group | ready | left | refill | loaded | lane | base | less | finalGroup | finalBits | finalLeft | len
  deriving DecidableEq
inductive Data where | row | key | value deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Slot := Symbol Mark Part
abbrev Frame := Structured Mark Data
def num (m : Mark) : Part := .word (.ref m)
def reg (m : Mark) : Slot := .word (.ref m)
def view (p : Part) : Slot := .object (.ref p)
def table := view (.tuple [.atom .row,num .mask])
def bucket := view (.tuple [num .hash,.atom .key,.atom .value])
def values (x : Request) (g : Nat) (s : Reference.Slots) : Env Mark Data where
  scalar
    | .start => x.start | .cap => x.t.width.toUInt64
    | .pos => x.pos.toUInt64 | .next => (x.pos+1).toUInt64
    | .mask => x.t.mask | .hash => x.pair.hash
    | .group => g.toUInt64 | .ready => x.bits g | .left => x.remaining.toUInt64
    | .refill => (g+64).toUInt64 | .loaded => x.bits (g+64)
    | .lane => (x.lane g).toUInt64 | .base => (g-64).toUInt64 | .less => x.bits g - 1
    | .finalGroup => x.advance.group.toUInt64 | .finalBits => x.advance.bits x.advance.group
    | .finalLeft => x.advance.remaining.toUInt64 | .len => x.t.len.toUInt64
  object
    | .row => x.t.row | .key => x.pair.key | .value => x.pair.value
  policy := x.policy
  memory _ := x.mem
  units := 0
  saved := s

theorem Table.width_word (t : Table) : t.width.toUInt64.toNat=t.width :=
  UInt64.toNat_ofNat_of_lt' t.fits
theorem Request.index_word (x : Request) : x.pos.toUInt64.toNat=x.pos := by
  have le : x.pos≤x.t.width := by rcases x.first.1 with e | h <;> omega
  exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt le x.t.fits)
theorem Table.capacity (t : Table) (src : liveAt f i=.ok (.reference t.row)) :
    runOp p f m (.scap n i)=.ok ⟨true,f.set! n (some (.word t.width.toUInt64)),m⟩ := by
  simp only [runOp,readIndexed,src,Table.row,Table.cells,Array.size_map,bind,Except.bind,pure,Except.pure];rfl
theorem Request.entry (x : Request) (h : x.hit.isSome) : x.hit=some x.pair := by
  cases e:x.hit <;> simp_all [Request.pair]
theorem Request.borrow (x : Request) (h : x.hit.isSome)
    (src : liveAt f i=.ok (.reference x.t.row)) (idx : readArg f a=.ok x.pos.toUInt64) :
    runOp p f m (.borrowCell j i a)=.ok ⟨true,f.set! j (some (.reference x.pair.bucket)),m⟩ := by
  have data : x.t.cells[x.pos]?.join=some x.pair.bucket := by
    rw [Table.at];change x.hit.map _ = _;rw [x.entry h];rfl
  simp only [runOp,idx,x.index_word,src,Table.row,data,bind,Except.bind,pure,Except.pure]
end Vive.Core.Reference.Library.MapScan
