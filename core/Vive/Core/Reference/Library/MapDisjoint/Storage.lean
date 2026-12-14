-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapDisjoint.Frames

/-! Ticket and payload stores have independent capacities. At a hit
    both count decrements describe the same query position. -/
namespace Vive.Core.Reference.Library.MapDisjoint
open Adapter
open Sparse.Occupancy
inductive Side where
  | keys | values
  deriving DecidableEq
namespace Side
def data : Side → Data | .keys => .keys | .values => .values
def after : Side → Data | .keys => .newKeys | .values => .newValues
def length : Side → Mark | .keys => .countKeys | .values => .countValues
def payload : Side → Part | .keys => ticket | .values => .atom .value
def cells (s : Side) (x : Batch) := match s with
  | .keys => x.keys.map (Option.map Ticket.encode)
  | .values => x.values
def len (s : Side) (x : Batch) := match s with
  | .keys => total x.keys | .values => total x.values
def item (s : Side) (x : Cursor) := match s with
  | .keys => x.ticket.encode | .values => x.value
def at_ (s : Side) (x : Cursor) := (s.cells x.batch)[x.i]?.join

variable (s : Side) (x : Cursor)
theorem stored : (fields x).object s.data = .indexed (s.len x.batch) (s.cells x.batch) := by cases s <;> rfl
theorem measured : (fields x).scalar s.length = (s.len x.batch).toUInt64 := by cases s <;> rfl
theorem resident : s.payload.value (fields x) = s.item x := by cases s <;> rfl
theorem fit : s.len x.batch < UInt64.size := by
  cases s
  · exact Nat.lt_of_le_of_lt (Batch.occupancy _) x.valid.keysFit
  · exact Nat.lt_of_le_of_lt (Batch.occupancy _) x.valid.valuesFit

theorem key_at : keys.at_ x = (x.batch.ticket x.i).map Ticket.encode := by
  simp only [at_,cells,Batch.ticket,Array.getElem?_map];cases x.batch.keys[x.i]? <;>rfl
theorem take (ok : x.at_ .hit) :
    (fields x).object s.after = .indexed (s.len x.batch-1) ((s.cells x.batch).set! x.i none) := by
  cases s
  · have removed := remove (inside ok.2.1)
    change (x.batch.install x.i x.ticket x.value).tickets = _
    have eq : total (x.batch.keys.set! x.i none)=total x.batch.keys-1 := by omega
    simp only [Batch.tickets,Batch.install,eq,len,cells]
    simp [Array.set!_eq_setIfInBounds]
  · have removed := remove (inside ok.2.2)
    have eq : total (x.batch.values.set! x.i none)=total x.batch.values-1 := by omega
    change (x.batch.install x.i x.ticket x.value).resultStore = _
    simp [Batch.resultStore,Batch.install,len,cells,-Array.set!_eq_setIfInBounds,eq]

def Evidence (k : Phase) (s : Side) (b : Bool) : Prop :=
  ∀ x : Group k, s.at_ x.val = if b then some (s.item x.val) else none

private theorem positive (h : x.original) : keys.at_ x=some (keys.item x) := by rw [key_at,h];rfl
private theorem negative (h : x.batch.ticket x.i=none) : keys.at_ x=none := by rw [key_at,h];rfl
private theorem selected (s : Side) (x : Cursor) (h : x.at_ .hit) : s.at_ x=some (s.item x) := by
  cases s
  · exact positive x h.2.1
  · exact h.2.2

def occupied? (k : Phase) (s : Side) : Option {b // Evidence k s b} :=
  match k,s with
  | .check .hole,.keys => some ⟨false,fun x => negative x.val x.property.2.2⟩
  | .fill .hole,.keys => some ⟨false,fun x => negative x.val x.property.2.2⟩
  | .check .hit,s => some ⟨true,fun x => selected s x.val x.property.2⟩
  | .fill .hit,s => some ⟨true,fun x => selected s x.val x.property.2⟩
  | .missing,.keys => some ⟨true,fun x => positive x.val x.property.2.2.1⟩
  | .missing,.values => some ⟨false,fun x => x.property.2.2.2⟩
  | _,_ => none

def read? (f : Frame) (i : Nat) : Option {s : Side // f.object? i=some (.atom s.data)} :=
  if h : f.object? i=some (.atom .keys) then some ⟨.keys,h⟩
  else if h : f.object? i=some (.atom .values) then some ⟨.values,h⟩ else none
variable {k : Phase} (a : Group k) {f : Frame}
theorem source (h : f.object? i=some (.atom s.data)) :
    liveAt ((world k a).slots f) i=.ok (.indexed (s.len a.val.batch) (s.cells a.val.batch)) := by
  rw [←stored];exact (world k a).held h
theorem store (h : f.object? i=some (.atom s.data)) :
    readIndexed ((world k a).slots f) i=.ok (s.len a.val.batch,s.cells a.val.batch) := by
  rw [readIndexed,s.source a h];rfl
end Side
end Vive.Core.Reference.Library.MapDisjoint
