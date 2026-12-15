-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Chunk
import Vive.Core.Reference.Library.UTF8.Unicode
import Vive.Core.Reference.Library.Bytes.Lanes.Buffer
import Vive.Core.Reference.Library.Adapter.Cases

/-! At every outer cursor, interpret the rest of the input as
    scalars beginning at the cursor. The selected word names
    exactly its next min(8, remaining) bytes. -/
namespace Vive.Core.Reference.Library.UTF8

open Adapter

structure Request where
  view : ByteView
  mem : Memory
  policy : RunPolicy
  sized : Bytes.sized view
  backed : Bytes.Backed mem view
abbrev Request.len (r : Request) := r.view.length
def Request.data (r : Request) := Bytes.byte r.mem r.view
def Request.answer (r : Request) := scan r.data r.len
theorem Request.exact (r : Request) : Exact r.data r.len r.answer := exact_scan ..
theorem Request.valid (r : Request) : r.answer.error=none ↔ Clean r.data r.len := success

structure Cursor where
  r : Request
  i : Nat
  le : i ≤ r.len
def Cursor.start (r : Request) : Cursor := ⟨r,0,Nat.zero_le _⟩
def Cursor.data (x : Cursor) := next x.r.data x.i
def Cursor.room (x : Cursor) := x.r.len-x.i
def Cursor.limit (x : Cursor) := UTF8.limit x.room
def Cursor.expected (x : Cursor) := advance x.i (scan x.data x.room)
def Cursor.packet (x : Cursor) := Bytes.Lanes.buffer x.data x.limit
def Cursor.consume (x : Cursor) := chunk (Bytes.Lanes.bytes x.packet) x.room

theorem Cursor.same (x : Cursor) : x.consume = chunk x.data x.room := Agree.chunk (fun _ h =>
  Bytes.Lanes.load _ (Nat.min_le_right ..) h)
theorem Cursor.pos_fit (x : Cursor) : x.i < 2^64 := Nat.lt_of_le_of_lt x.le x.r.sized
theorem Cursor.room_fit (x : Cursor) : x.room < 2^64 := Nat.lt_of_le_of_lt (Nat.sub_le ..) x.r.sized
theorem Cursor.completes (x : Cursor) : x.i+x.room=x.r.len := Nat.add_sub_of_le x.le
theorem Cursor.starts (r : Request) : (Cursor.start r).expected = r.answer := by simp [expected,data,room,start,Request.answer]
theorem Cursor.progress (x : Cursor) (more : 0<x.room) : Progress x.data x.room x.consume := by rw [x.same]; exact UTF8.progress _ more
theorem Cursor.finish (x : Cursor) (empty : x.room=0) : x.expected = UTF8.valid x.i := by rw [expected,empty,end_]; rfl
theorem Cursor.failed (x : Cursor) (more : 0<x.room) (bad : x.consume.error ≠ none) :
    x.expected = advance x.i x.consume := by rw [expected,(x.progress more).failed bad]
def Cursor.resume (x : Cursor) (more : 0<x.room) (ok : x.consume.error = none) : Cursor :=
  ⟨x.r,x.i+x.consume.used,by have := ((x.progress more).advance ok).2.1; have := x.completes; omega⟩
theorem Cursor.advanced (x : Cursor) (more : 0<x.room) (ok : x.consume.error = none) :
    (x.resume more ok).expected = x.expected ∧ (x.resume more ok).room < x.room := by
  obtain ⟨pos,le,eq⟩ := (x.progress more).advance ok
  have size : (x.resume more ok).room=x.room-x.consume.used := by simp [resume,room,Nat.sub_sub]
  refine ⟨?_,by rw [size]; omega⟩
  unfold expected
  rw [eq,advance_more,size]
  simp only [resume,data,next_more]

abbrev Live := {x : Cursor // 0<x.room}
def validated (v : Verdict) := v.error.isNone
def err (v : Verdict) := v.error.map (Value.word ∘ Nat.toUInt64)
def form (r : Request) (v : Verdict) := #[Bytes.view r.view,word v.used.toUInt64,err v]
def args (r : Request) := #[Bytes.view r.view,none,none]
def spec (r : Request) : Call := ⟨args r,r.mem,r.policy,r.len,validated r.answer,form r r.answer,r.mem⟩

inductive Operation where | validate | valid | tagged | scan
  deriving DecidableEq
def Operation.all : List Operation := [.validate,.valid,.tagged,.scan]
def Operation.name : Operation → String | .validate | .tagged | .scan => "validate" | .valid => "valid"
def Operation.shape (q : Operation) (proc : CheckedProc) : Bool :=
  let args : List (Ty × Bool) := proc.decl.args.map (fun s => (s.ty,s.live))
  match q,args with
  | .validate,[(.bytes,true),(.word,false),(.word,false),(.word,false)]
  | .valid,[(.bytes,true),(.word,false)] | .valid,[(.bytes,true),(.boolean,false)]
  | .scan,[(.bytes,true),(.word,false),(.word,false)]
  | .tagged,[(.bytes,true),(.named ..,false)] => true
  | _,_ => false
def Operation.args (r : Request) : Operation → Slots
  | .validate => #[Bytes.view r.view,none,none,none]
  | .valid | .tagged => #[Bytes.view r.view,none]
  | .scan => UTF8.args r
def Operation.output (r : Request) (v : Verdict) : Operation → Slots
  | .validate => #[Bytes.view r.view,word (if validated v then 0 else 1),word v.used.toUInt64,word (v.error.getD 0).toUInt64]
  | .valid => #[Bytes.view r.view,word (if validated v then 1 else 0)]
  | .tagged => #[Bytes.view r.view,some (.record (if validated v then
      [.word 0,.word v.used.toUInt64] else [.word 1,.word v.used.toUInt64,.word (v.error.getD 0).toUInt64]))]
  | .scan => form r v
def Operation.spec (q : Operation) (r : Request) : Call :=
  let ok := match q with | .scan => validated r.answer | _ => true
  ⟨q.args r,r.mem,r.policy,r.len,ok,q.output r r.answer,r.mem⟩

end Vive.Core.Reference.Library.UTF8
