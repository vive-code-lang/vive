-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapDisjoint.Cursor
import Vive.Core.Reference.Library.Adapter.Flow.Reader
import Vive.Core.Reference.Library.Adapter.Structure

/-! The loop heads retain only live state. The checker carries
    private scratch registers through from the preceding segment. -/
namespace Vive.Core.Reference.Library.MapDisjoint
open Adapter
open Sparse.Occupancy (total)
inductive Mark where
  | width | mask | countKeys | countValues | index | next | pos | hash
  deriving DecidableEq
inductive Data where
  | keys | values | cells | newKeys | newValues | newCells | key | value
  deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Slot := Symbol Mark Part
abbrev Frame := Structured Mark Data
def reg (m : Mark) : Slot := .word (.ref m)
def num (m : Mark) : Part := .word (.ref m)
def obj (v : Data) : Slot := .object (.atom v)
def map : Part := .tuple [.atom .cells,num .mask]
def ticket : Part := .tuple [num .pos,num .hash,.atom .key]
def bucket : Part := .tuple [num .hash,.atom .key,.atom .value]
def held : Part := .tuple [map,.atom .keys,num .width]
def args : Frame := #[.object held,obj .values,.vacant]

def fields (x : Cursor) : Env Mark Data where
  scalar
    | .width => x.width.toUInt64 | .mask => x.batch.mask
    | .countKeys => (total x.batch.keys).toUInt64 | .countValues => (total x.batch.values).toUInt64
    | .index => x.i.toUInt64 | .next => (x.i+1).toUInt64
    | .pos => x.ticket.pos | .hash => x.ticket.hash
  object
    | .keys => x.batch.tickets | .values => x.batch.resultStore | .cells => x.batch.buckets
    | .newKeys => (x.batch.install x.i x.ticket x.value).tickets
    | .newValues => (x.batch.install x.i x.ticket x.value).resultStore
    | .newCells => (x.batch.install x.i x.ticket x.value).buckets
    | .key => x.ticket.key | .value => x.value
  policy := x.policy
  memory
    | 0 => x.mem
    | 1 => x.batch.releaseKeys x.mem
    | _ => x.batch.released x.mem
  saved := x.saved
  units := 0
def world (k) (x : Group k) := (fields x.val).structured

def inspect (i : Slot) : Flow.Site Frame Nat :=
  ⟨6,#[.vacant,obj .values,.object map,.saved 3,obj .keys,reg .width,.saved 6,.saved 7,.saved 8,.saved 9,i,
       .saved 11,.saved 12,.saved 13,.saved 14,.saved 15,.saved 16,.saved 17,.saved 18,.saved 19,.saved 20],0⟩
def fill (i : Slot) (changed := false) : Flow.Site Frame Nat :=
  ⟨15,#[.vacant,obj (if changed then .newValues else .values),.vacant,.saved 3,
        obj (if changed then .newKeys else .keys),reg .width,.saved 6,.saved 7,.saved 8,.saved 9,.saved 10,
        obj (if changed then .newCells else .cells),reg .mask,.saved 13,.saved 14,i,
        .saved 16,.saved 17,.saved 18,.saved 19,.saved 20],0⟩
def site : Phase → Flow.Site Frame Nat
  | .start _ => ⟨0,args.enter 18,0⟩
  | .check _ | .missing => inspect (reg .index)
  | .fill _ => fill (reg .index)

def target : Phase → Flow.Target Frame Nat
  | .start false | .missing => .done ⟨false,args,0⟩
  | .start true => .more (inspect (.word (.lit 0)))
  | .check .done => .more (fill (.word (.lit 0)))
  | .check _ => .more (inspect (reg .next))
  | .fill .done => .done ⟨true,#[.vacant,.vacant,.object map],2⟩
  | .fill v => .more (fill (reg .next) (v==.hit))

def answer (x : Cursor) : Flow.End Slots Memory :=
  let c := spec x.toRequest
  ⟨c.ok,c.out,c.final⟩
def selected (x : Cursor) : Flow.End Slots Memory :=
  ⟨true,(x.batch.refill x.i (x.width-x.i)).restored,x.batch.released x.mem⟩
def result : (k : Phase) → Group k → Flow.End Slots Memory
  | .fill _,x => selected x.val
  | _,x => answer x.val
def potential : (k : Phase) → Group k → Nat
  | .start _,x => 2*x.val.width+3
  | .fill _,x => x.val.width-x.val.i+1
  | _,x => 2*x.val.width-x.val.i+2
def scheme : Flow.Scheme Group Mark Part := ⟨world,site,result,potential,target⟩
end Vive.Core.Reference.Library.MapDisjoint
