-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Compact

/-! Read a buffer edit using the same source path for the length,
    cursor and selected element. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
open Core Reference Library
open Adapter.Structured (live)

namespace Case

def compare (b : Case) (f : IR.Cmp) (a c : Address) : Option (Adapter.Comparison b.world f a c) :=
  match f,c with
  | .lt,.ref (.len base) =>
    b.using? .cursor fun r kind h =>
      if at_ : a = r.key ∧ base = r.base then some ⟨r.result.isSome,fun x => by
        change decide (x.val.env.number a < (x.val.cells base).size.toUInt64) = _
        rw [at_.1,at_.2]
        exact (h x).within kind⟩
      else none
  | .lt,.lit 1 =>
    b.using? .single fun r kind h =>
      if at_ : a = r.key then some ⟨r.result.isSome,fun x => by
        change decide (x.val.env.number a < 1) = _
        have slot : Storage r.mode (x.val.holder r.base) := (h x).1
        rw [kind] at slot
        rw [at_,←(h x).present,kind,slot.one]⟩
      else none
  | _,_ => none

private def compact (b : Case) (r : Access) (t : Transfer) (owner : Atom)
    (buffer : ∀ x : b.Given, x.val.isBuffer r.base) (contents : ∀ x : b.Given, Row x.val r.base r.pos t owner)
    (op : Op) (s : Frame) (m : Nat) : Option (Adapter.Effect b.world op s m) :=
  match op with
  | .compactOpen d src pos => do
    if h : s.slot src = some r.src ∧ s.number? pos = some r.key then
      return ⟨true,(s.set! src .vacant).set! d (.object (.atom (.opened r.base r.pos))),m,fun x => by
        have row := contents x
        dsimp only [world,Adapter.World.structured,env]
        have pos_ := Adapter.Env.arg x.val.env.structured h.2
        change readArg _ _ = .ok (x.val.env.number r.key) at pos_
        rw [Access.key,Input.position] at pos_
        rw [row.start (buffer x) (live x.val.env h.1) pos_,Adapter.Env.put,Adapter.Env.put]
        rfl⟩
    none
  | .compactNext c d => do
    if h : s.slot c = some (.atom (.opened r.base r.pos)) then
      return ⟨true,(s.set! c (.object (.atom (.taken r.base r.pos)))).set! d t.old.symbol,m,fun x => by
        dsimp only [world,Adapter.World.structured,env]
        rw [(contents x).take (live x.val.env h),Adapter.Env.put,Adapter.Env.put]
        simp only [world,Adapter.World.structured,Adapter.Payload.render]
        rfl⟩
    none
  | .compactKeep c i => do
    if h : s.slot c = some (.atom (.taken r.base r.pos)) ∧ s.slot i = some t.item then
      return ⟨true,(s.set! c (.object (.atom (.kept r.base r.pos owner)))).set! i .vacant,m,fun x => by
        dsimp only [world,Adapter.World.structured,env]
        rw [(contents x).keep (live x.val.env h.1) (live x.val.env h.2),Adapter.Env.put,Adapter.Env.put]
        rfl⟩
    none
  | .compactClose d c => do
    if h : s.slot c = some (.atom (.kept r.base r.pos owner)) then
      return ⟨true,(s.set! c .vacant).set! d (.object (.atom owner)),m,fun x => by
        dsimp only [world,Adapter.World.structured,env]
        rw [(contents x).close (live x.val.env h),Adapter.Env.put,Adapter.Env.put]
        rfl⟩
    none
  | _ => none

def cursor (b : Case) (op : Op) (s : Frame) (m : Nat) : Option (Adapter.Effect b.world op s m) :=
  b.using? .cursor fun r kind proof =>
    let buffer := fun x => (proof x).buffer kind
    match op with
    | .len d src =>
      if h : s.slot src = some r.src then
        some ⟨true,s.set! d (.word (.ref (.len r.base))),m,fun x => by
          dsimp only [world,Adapter.World.structured,env]
          rw [Input.len (buffer x) (live x.val.env h),Adapter.Env.put]
          rfl⟩
      else none
    | other => match hit : r.result with
      | none => none
      | some t => match next : t.next with
        | .atom owner => b.compact r t owner buffer (fun x => (proof x).contents kind hit next) other s m
        | _ => none

end Case
end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
