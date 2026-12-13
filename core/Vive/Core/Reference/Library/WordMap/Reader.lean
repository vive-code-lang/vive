-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Lookup

/-! Follow the lookup, projection and metadata workers. The only loop
    summary is the checked candidate probe. The remaining instructions
    preserve the identity of every symbolic field and temporary reference. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Inspect
open Adapter

structure Status where
  found : Bool
  empty : Bool
  deriving DecidableEq

structure Sample (status : Status) where
  table : Table
  valid : table.Valid
  key : UInt64
  value : UInt64
  lookup : table.get key = if status.found then some value else none
  empty : decide (table.len = 0) = status.empty
  policy : RunPolicy
  mem : Memory

inductive Mark where
  | key | value | hash | mask | width | quarter | count | capacity | cursor
  deriving DecidableEq
abbrev Frame := Structured Mark Unit
abbrev Part := Payload Mark Unit
abbrev Slot := Symbol Mark Part

def register (r : Mark) : Slot := .word (.ref r)
def literal (w : UInt64) : Slot := .word (.lit w)
def field (r : Mark) : Part := .word (.ref r)
def storage : Part := .atom ()
def owner : Part := .tuple [storage,field .mask]
def view : Slot := .object (.ref owner)

variable {status : Status}
def values (d : Sample status) : Env Mark Unit where
  scalar
    | .key => d.key
    | .value => d.value
    | .hash => digest d.key
    | .mask => mask d.table.width
    | .width => d.table.width.toUInt64
    | .quarter => d.table.width.toUInt64 >>> 2
    | .count => d.table.len.toUInt64
    | .capacity => d.table.capacity.toUInt64
    | .cursor => (d.table.cursor d.key).toUInt64
  object _ := d.table.storage
  policy := d.policy
  memory m := if m = 0 then d.mem else d.table.disposed d.mem
  units := d.table.depth d.key

abbrev env (d : Sample status) := (values d).structured

private def probe : Lookup Mark Unit := ⟨(),.mask,.key,.hash,.cursor,.word (.ref .value)⟩

private theorem resident (x : Sample status) : probe.Describes (env x) status.found := by
  refine ⟨x.table,x.key,wordValue,x.valid,Nat.le_refl _,rfl,?_,?_⟩
  · rw [x.lookup]; cases status.found <;> rfl
  · unfold Candidate.result
    rw [x.lookup]; cases status.found <;> rfl

private def calculate (status : Status) (f : IR.Bin) (a b : Number Mark) :
    Option (Calculation (env (status := status)) f a b) :=
  match f,a,b with
  | .add,.ref .mask,.lit n =>
    if h : n = 1 then some ⟨.ref .width,fun x => by subst n; exact UInt64.sub_add_cancel ..⟩ else none
  | .shr,.ref .width,.lit n =>
    if h : n = 2 then some ⟨.ref .quarter,fun _ => by subst n; rfl⟩ else none
  | .sub,.ref .width,.ref .quarter => some ⟨.ref .capacity,fun x => room_op x.valid.layout.fits⟩
  | _,_,_ => none

private theorem empty (x : Sample status) : IR.Cmp.eq.eval x.table.len.toUInt64 0 = status.empty := by
  have fit := Nat.lt_of_le_of_lt x.table.len_le x.valid.layout.fits
  rw [←x.empty]
  apply Bool.eq_iff_iff.mpr
  simp [IR.Cmp.eval,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' fit]

private def indexed (s : Frame) (i : Nat) (status : Status) :
    Option (PLift (∀ x : Sample status, readIndexed ((env x).slots s) i = .ok (x.table.len,x.table.buckets))) :=
  if h : s.object? i = some storage ∨ s.object? i = some (.ref storage) then
    some ⟨fun x => by rcases h with hit | hit <;> rw [readIndexed,(env x).held hit] <;> rfl⟩ else none

private def primitive (status : Status) (op : Op) (s : Frame) (m : Nat) :
    Option (Adapter.Effect (env (status := status)) op s m) := match op with
  | .slen dst i => do
    let h ← indexed s i status
    return ⟨true,s.set! dst (register .count),m,fun x => by
      simp only [runOp,Env.put,h.down x,bind,Except.bind,pure,Except.pure]; rfl⟩
  | .scap dst i => do
    let h ← indexed s i status
    return ⟨true,s.set! dst (register .width),m,fun x => by
      simp only [runOp,Env.put,h.down x,bind,Except.bind,pure,Except.pure,Table.buckets_size]; rfl⟩
  | .drop i =>
    if h : s.object? i = some owner ∧ m = 0 then some ⟨true,s.set! i .vacant,1,fun x => by
      have live : liveAt ((env x).slots s) i = .ok x.table.owner := (env x).held h.1
      simp only [runOp,Env.put,live,h.2,Table.release_owner,bind,Except.bind,pure,Except.pure]; rfl⟩ else none
  | _ => none

def reader [DecidableEq Instr] (p : Checked) (status : Status) : Reader (env (status := status)) p where
  worker := probe.worker? p resident
  calculate := calculate status
  compare f a b := match f,a,b with
    | .eq,.ref .count,.lit n => if h : n = 0 then some ⟨status.empty,fun x => by subst n; exact empty x⟩ else none
    | _,_,_ => none
  primitive op s m := primitive status op s m <|> structured? values op s m

end Inspect

end Vive.Core.Reference.Library.WordMap
