-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Iteration.Reader
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! Full consumption is linear in the remaining width and pair count.
    On exhaustion a drain can return its empty table at the original
    width, or release it just as a consuming iterator does. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Iteration.Discard
open Adapter
open Inspect (Sample Part Mark Frame held)

inductive Mode where | dispose (k : Kind) | recover
def Mode.kind : Mode → Kind | .dispose k => k | .recover => .drain
def Mode.locals : Mode → Nat | .dispose .drain => 3 | _ => 2
def Mode.args (c : Cursor) : Mode → Slots
  | .dispose k => #[some (c.value k)]
  | .recover => #[some (c.value .drain),none]
def Mode.output (c : Cursor) : Mode → Slots
  | .dispose _ => #[none]
  | .recover => #[none,some (Table.blank c.width).owner]
def Mode.final (c : Cursor) (m : Memory) : Mode → Memory
  | .dispose _ => c.table.disposed m
  | .recover => m
def units (c : Cursor) := c.width-c.pos+c.len
def Mode.spec (q : Mode) (r : Inspect.Request) : Call :=
  ⟨q.args r.cur,r.mem,r.policy,units r.cur,true,q.output r.cur,q.final r.cur r.mem⟩

def start (q : Mode) (changed : Bool) : Frame :=
  let h := if changed then (Inspect.owner q.kind true (.ref .newPos)).symbol else held q.kind
  if q.kind=.into then #[h,.vacant,.vacant] else #[h,.vacant,.vacant,.vacant]
def finish : Mode → Flow.End Frame Nat
  | .dispose _ => ⟨true,#[.vacant],1⟩
  | .recover => ⟨true,#[.vacant,Inspect.map.symbol],0⟩
abbrev env (q : Mode) (s : Bool) := Inspect.env (.next q.kind) (s:=s)
def scheme (q : Mode) : Flow.Scheme Sample Mark Part where
  world := env q
  site _ := ⟨0,start q false,0⟩
  result _ x := ⟨true,q.output x.cur,q.final x.cur x.mem⟩
  potential _ x := units x.cur+1
  target b := if b then .more ⟨0,start q true,0⟩ else .done (finish q)

private theorem same (q : Mode) (c : Cursor) :
    q.output c.rest=q.output c ∧ q.final c.rest m=q.final c m := by
  cases q
  · unfold Mode.output Mode.final Table.disposed
    rw [show c.rest.table.width=c.table.width from c.rest_width]; exact ⟨rfl,rfl⟩
  · simp [Mode.output,Mode.final]

theorem sound (q : Mode) : (scheme q).sound := by
  intro b x
  cases b
  · have empty : x.cur.head=none := x.head
    have zero := x.cur.empty.mp empty
    refine ⟨?_,?_⟩
    · cases q
      · rfl
      · have h := Table.blank_of_zero x.cur.table zero
        symm
        change Flow.End.mk true #[none,some x.cur.table.owner] x.mem = ⟨true,#[none,some (Table.blank x.cur.width).owner],x.mem⟩
        exact congrArg (fun t : Table => Flow.End.mk true #[none,some t.owner] x.mem) h
    · change x.cur.skip+1 ≤ units x.cur+1
      rw [Cursor.skip_none empty]; omega
  · have head : x.cur.head=some x.item := x.head
    refine ⟨⟨_,Sample.of x.cur.rest x.valid.next x.policy x.mem⟩,rfl,?_,?_,?_⟩
    · obtain ⟨out,mem⟩ := same (m:=x.mem) q x.cur
      change Flow.End.mk true (q.output x.cur.rest) (q.final x.cur.rest x.mem) = ⟨true,q.output x.cur,q.final x.cur x.mem⟩
      rw [out,mem]
    · rcases q with (_ | _) | _ <;> rfl
    · have travel := x.valid.circuit head
      have step := x.valid.count head
      change x.cur.skip+1+(units x.cur.rest+1) ≤ units x.cur+1
      unfold units; omega

end Iteration.Discard

end Vive.Core.Reference.Library.WordMap
