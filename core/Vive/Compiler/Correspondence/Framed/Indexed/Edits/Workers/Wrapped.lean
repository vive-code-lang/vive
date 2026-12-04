-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Compact

/-! Interpret the outer position guard and the compaction cursor
    while following linked resident editors through their calls. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
open Core Reference Library
open Adapter.Structured (live)

namespace Wrapped

def compare (b : Wrapped) (f : IR.Cmp) (a c : Address) : Option (Adapter.Comparison b.world f a c) :=
  match f,a,c with
  | .lt,pos,.ref .len =>
    if at_ : pos = b.index then some ⟨b.below,fun x => by
      change decide (x.val.val.env.number pos < x.val.val.cells.size.toUInt64) = _
      rw [at_,Wrapped.index,Input.position]
      exact x.property.2⟩
    else none
  | _,_,_ => none

private def primitive (b : Wrapped) (op : Op) (s : Frame) (m : Nat) : Option (Adapter.Effect b.world op s m) :=
  match op with
  | .len d src =>
    if h : s.slot src = some (initial []) then
      some ⟨true,s.set! d (.word length_),m,fun x => by
        dsimp only [world,Adapter.World.structured,env]
        rw [Input.len x.property.1 (live x.val.val.env h),Adapter.Env.put]
        rfl⟩
    else none
  | .compactOpen d src pos => do
    let f ← b.front?
    if h : s.slot src = some (initial []) ∧ s.number? pos = some b.index then
      return ⟨true,(s.set! src .vacant).set! d (.object (.atom (.opened b.key))),m,fun x => by
        have row := f.contents x
        dsimp only [world,Adapter.World.structured,env]
        have pos_ := Adapter.Env.arg x.val.val.env.structured h.2
        change readArg _ _ = .ok (x.val.val.env.number b.index) at pos_
        rw [Wrapped.index,Input.position] at pos_
        rw [row.start x.property.1 (live x.val.val.env h.1) pos_,Adapter.Env.put,Adapter.Env.put]
        rfl⟩
    none
  | .compactNext c d => do
    let f ← b.front?
    if h : s.slot c = some (.atom (.opened b.key)) then
      return ⟨true,(s.set! c (.object (.atom (.taken b.key)))).set! d f.row.old.symbol,m,fun x => by
        dsimp only [world,Adapter.World.structured,env]
        rw [(f.contents x).take (live x.val.val.env h),Adapter.Env.put,Adapter.Env.put]
        simp only [world,Adapter.World.structured,Adapter.Payload.render]
        rfl⟩
    none
  | .compactKeep c i => do
    let f ← b.front?
    if h : s.slot c = some (.atom (.taken b.key)) ∧ s.slot i = some f.row.item then
      return ⟨true,(s.set! c (.object (.atom (.kept b.key f.owner)))).set! i .vacant,m,fun x => by
        dsimp only [world,Adapter.World.structured,env]
        rw [(f.contents x).keep (live x.val.val.env h.1) (live x.val.val.env h.2),Adapter.Env.put,Adapter.Env.put]
        rfl⟩
    none
  | .compactClose d c => do
    let f ← b.front?
    if h : s.slot c = some (.atom (.kept b.key f.owner)) then
      return ⟨true,(s.set! c .vacant).set! d (.object (.atom f.owner)),m,fun x => by
        dsimp only [world,Adapter.World.structured,env]
        rw [(f.contents x).close (live x.val.val.env h),Adapter.Env.put,Adapter.Env.put]
        rfl⟩
    none
  | other => do
    let effect ← readerOp b.toCase other s m
    return ⟨effect.ok,effect.out,effect.final,fun x => effect.sound x.val⟩

def reader (b : Wrapped) (p : Checked) : Adapter.Reader b.world p := {primitive := primitive b,compare := b.compare}

end Wrapped
end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
