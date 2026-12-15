-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Replace.Model
import Vive.Core.Reference.Library.Adapter.Specialize

namespace Vive.Core.Reference.Library.BytePool.Replace
open Machine Adapter
open Vive.Core.Compaction.Replace (taken kept takeOne keepOne closeOne)

private def compare (b : Bool) (op : IR.Cmp) (lhs rhs : Number Mark) : Option (Comparison (world b) op lhs rhs) :=
  match op,lhs,rhs with
  | .lt,.ref .id,.ref .count => some ⟨b,fun x=>x.val.guard_.trans x.property⟩
  | _,_,_ => none

private def primitive (b : Bool) (op : Op) (s : Frame) (m : Nat) :
    Option (Adapter.Effect (world b) op s m) :=
  match op with
  | .len d i =>
    if h : s.object? i=some (.atom .rows) then
      some ⟨true,s.set! d (.word (.ref .count)),m,fun x => by
        have hold : liveAt ((world b x).slots s) i=.ok (.buffer x.val.pool.rowCap x.val.cells) := (world b x).held h
        have len : readLength ((world b x).slots s) i=.ok x.val.pool.entries.size := by
          rw [readLength,hold];change Except.ok (x.val.pool.entries.map Entry.record).size=_
          rw [Array.size_map]
        dsimp only; simp only [runOp,len,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | .compactOpen d i ptr =>
    if h : b=true ∧ s.object? i=some (.atom .rows) ∧ s.number? ptr=some (.ref .id) then
      some ⟨true,(s.set! i .vacant).set! d (atom .opened),m,fun x => by
        have hold : liveAt ((world b x).slots s) i=.ok (.buffer x.val.pool.rowCap x.val.cells) := (world b x).held h.2.1
        have addr : readArg ((world b x).slots s) ptr=.ok x.val.id := (world b x).arg h.2.2
        have lt := x.val.below (x.property.trans h.1)
        dsimp only; simp only [runOp,readBuffer,hold,addr,if_neg (Nat.not_lt_of_ge (Nat.le_of_lt lt)),Env.put,
          bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | .compactNext i d =>
    if h : b=true ∧ s.object? i=some (.atom .opened) then
      some ⟨true,(s.set! i (atom .taken)).set! d (.object (item .payload)),m,fun x => by
        have held : liveAt ((world b x).slots s) i=.ok (.compact x.val.pool.rowCap
          (.startAt x.val.cells x.val.id.toNat)) := (world b x).held h.2
        have take := takeOne _ (x.val.at_ (x.property.trans h.1))
        dsimp only; simp only [runOp,readCompact,held,take,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | .compactKeep i d =>
    if h : s.object? i=some (.atom .taken) ∧ s.object? d=some (item .proposal) then
      some ⟨true,(s.set! i (atom .kept)).set! d .vacant,m,fun x => by
        have held : liveAt ((world b x).slots s) i=.ok (.compact x.val.pool.rowCap
          (taken x.val.cells x.val.id.toNat)) := (world b x).held h.1
        have value : liveAt ((world b x).slots s) d=.ok x.val.updated.record := (world b x).held h.2
        dsimp only; simp only [runOp,readCompact,held,value,keepOne,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | .compactClose d i =>
    if h : b=true ∧ s.object? i=some (.atom .kept) then
      some ⟨true,(s.set! i .vacant).set! d (atom .updated),m,fun x => by
        have held : liveAt ((world b x).slots s) i=.ok (.compact x.val.pool.rowCap
          (kept x.val.cells x.val.id.toNat x.val.updated.record)) := (world b x).held h.2
        have close := closeOne _ (x.val.below (x.property.trans h.1)) x.val.updated.record
        have eq : x.val.cells.setIfInBounds x.val.id.toNat x.val.updated.record=x.val.result.entries.map Entry.record :=
          Array.map_setIfInBounds.symm
        dsimp only; simp only [runOp,readCompact,held,close,eq,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | .drop i =>
    if h : s.object? i=some (.atom .payload) ∧ m=0 then
      some ⟨true,s.set! i .vacant,1,fun x => by
        dsimp only; simp only [runOp,(world b x).held h.1,Env.put,h.2,bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | op => structured? (env b) op s m

def reader (p : Checked) (b : Bool) : Reader (world b) p :=
  {primitive:=primitive b,compare:=compare b}

def paths (p : Checked) : Cases Input.spec Bool Mark Part p :=
  ⟨[false,true],by decide,Input.found,fun b=>world b ∘ site,pattern,
   fun b s=>meaning b (site s),fun b=>(reader p b).specialize site⟩

def certify? (p : Checked) (q : CheckedProc) := (paths p).certify? q

end Vive.Core.Reference.Library.BytePool.Replace
