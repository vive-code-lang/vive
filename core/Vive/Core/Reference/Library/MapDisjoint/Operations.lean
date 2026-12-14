-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapDisjoint.Storage

/-! Follow the selected checks, transfers, and releases through their
    actual register operands. Neither the query nor the bucket index
    can be substituted for the other. -/
namespace Vive.Core.Reference.Library.MapDisjoint
open Adapter
open Sparse.Occupancy
variable {k : Phase} {f : Frame} {s : Side}

private theorem index (x : Group k) (ix : f.number? a=some (.ref .index)) :
    readArg ((world k x).slots f) a=.ok x.val.i.toUInt64 := (world k x).arg ix

private theorem probe (h : s.Evidence k b) (row : f.object? i=some (.atom s.data))
    (ix : f.number? a=some (.ref .index)) (x : Group k) :
    runOp p ((world k x).slots f) m (.shas i a)=.ok ⟨b,(world k x).slots f,m⟩ := by
  have e := h x
  unfold Side.at_ at e
  simp only [runOp,s.store x row,index x ix,x.val.index,e,bind,Except.bind,pure,Except.pure]
  cases b <;> rfl

private def take (k : Phase) (s : Side) (f : Frame) (m i a j)
    (row : f.object? i=some (.atom s.data)) (ix : f.number? a=some (.ref .index)) :
    Option (Adapter.Effect (world k) (.stake i a j) f m) := do
  let ⟨b,h⟩ ← s.occupied? k
  match b with
  | false =>
    return ⟨false,f,m,fun x => by
      have e : (s.cells x.val.batch)[x.val.i]?.join=none := h x
      simp only [runOp,s.store x row,index x ix,x.val.index,e,bind,Except.bind,pure,Except.pure]⟩
  | true =>
    if live : k=.fill .hit then
      let out := (f.set! i (obj s.after)).set! j s.payload.symbol
      return ⟨true,out,m,fun x => by
        have ready : x.val.at_ .hit := by subst k;exact x.property.2
        have e : (s.cells x.val.batch)[x.val.i]?.join=some (s.item x.val) := h x
        simp only [runOp,s.store x row,index x ix,x.val.index,e,out,Env.put,bind,Except.bind,pure,Except.pure]
        rw [←s.take x.val ready,←s.resident x.val]
        cases s <;> rfl⟩
    else none

private def put (f : Frame) (m i a j) (row : f.object? i=some (.atom .cells))
    (ix : f.number? a=some (.ref .pos)) (pair : f.object? j=some bucket) :
    Adapter.Effect (world (.fill .hit)) (.sput i a j) f m :=
  ⟨true,(f.set! j .vacant).set! i (obj .newCells),m,fun x => by
    let y := x.val
    let e := world (.fill .hit) x
    have bank : readIndexed (e.slots f) i=.ok (total y.batch.cells,y.batch.cells) := by
      rw [readIndexed,e.held row];rfl
    have value : liveAt (e.slots f) j=.ok (y.ticket.pair y.value).bucket := e.held pair
    have pos : readArg (e.slots f) a=.ok y.ticket.pos := e.arg ix
    have vacant := y.valid.vacancy y.i y.ticket x.property.2.2.1
    have count := add vacant (y.ticket.pair y.value).bucket
    change runOp _ (e.slots f) _ _ = _
    simp only [runOp,bank,pos,vacant,value,Env.put,bind,Except.bind,pure,Except.pure]
    rw [←count];rfl⟩

private def release (s : Side) (f : Frame) (m i) (row : f.object? i=some (.atom s.data)) :
    Option (Adapter.Effect (world (.fill .done)) (.releaseEmpty i) f m) :=
  if h : m = (if s=.keys then 0 else 1) then
    some ⟨true,f.set! i .vacant,m+1,fun x => by
      have ready : x.val.batch.Ready x.val.batch.keys.size := by
        rw [←show x.val.i=x.val.batch.keys.size from x.property.2];exact x.property.1
      have n : s.len x.val.batch=0 := by cases s;exact ready.empty.1;exact ready.empty.2
      simp only [runOp,s.source x row,n,Env.put,bind,Except.bind,pure,Except.pure]
      subst m
      cases s <;> simp only [Side.cells,Array.size_map] <;> rfl⟩
  else none

def primitive (k : Phase) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world k) op f m) :=
  match k,op with
  | k,.slen dst i => do
    let ⟨s,src⟩ ← Side.read? f i
    return ⟨true,f.set! dst (reg s.length),m,fun x => by
      simp only [runOp,s.store x src,Env.put,bind,Except.bind,pure,Except.pure]
      rw [←s.measured x.val];rfl⟩
  | k,.shas i a => do
    let ⟨s,src⟩ ← Side.read? f i
    let ⟨b,h⟩ ← s.occupied? k
    if ix : f.number? a=some (.ref .index) then return ⟨b,f,m,fun x => probe h src ix x⟩
    none
  | k,.stake i a j => do
    let ⟨s,src⟩ ← Side.read? f i
    if ix : f.number? a=some (.ref .index) then take k s f m i a j src ix else none
  | .fill .hit,.sput i a j =>
    if h : f.object? i=some (.atom .cells) ∧ f.number? a=some (.ref .pos) ∧ f.object? j=some bucket then
      some (put f m i a j h.1 h.2.1 h.2.2)
    else none
  | .fill .done,.releaseEmpty i => do
    let ⟨s,src⟩ ← Side.read? f i
    release s f m i src
  | k,other => structured? (fun x : Group k => fields x.val) other f m

end Vive.Core.Reference.Library.MapDisjoint
