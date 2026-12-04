-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Requests
import Vive.C.Sync.Native.Interpret

/-! Mapping the symbolic operands into concrete frame cells preserves request decoding and the staged writes of every response. This includes the pointer, length and capacity fields passed by value to the mutex provider. -/
namespace Vive.C.Sync.Lock

open Callback.Workers (Map Slots Cell)
open Native (Question)
open Native.Bind (question)

def Buffer.map (f : W → X) (d : Buffer W) := Buffer.mk (f d.data) (f d.len) (f d.cap)

def Request.rename (f : W → X) (g : α → β) : Request W α → Request X β
  | .init => .init
  | .put b n => .put (b.map f) (g n)
  | .take b => .take (b.map f)
  | .free b => .free (b.map f)
  | .create b => .create (b.map f)
  | .retain k => .retain (f k)
  | .release k => .release (f k)
  | .lock k w => .lock (f k) (f w)
  | .unlock k b => .unlock (f k) (b.map f)
  | .close k => .close (f k)

def Reply.rename (f : W → X) (g : α → β) : Reply W α → Reply X β
  | .refused => .refused
  | .ack => .ack
  | .id k => .id (f k)
  | .buffer d => .buffer (d.map f)
  | .item d v => .item (d.map f) (g v)

def Event.rename (f : W → X) (g : α → β) (s : Event W α) := Event.mk (s.request.rename f g) (s.reply.rename f g)

abbrev Request.map (f : W → X) := Request.rename f f
abbrev Reply.map (f : W → X) := Reply.rename f f
def Event.map (f : W → X) (s : Event W) := Event.mk (s.request.map f) (s.reply.map f)

variable (f : Map W V X Y) (xs : Slots W V)

theorem reads (i : Nat) : read (f.slots xs) i = (read xs i).map f.word := by
  simp only [read,Map.slots,List.getElem?_map]
  cases xs[i]? with
  | none => rfl
  | some c => cases c <;> rfl

private theorem buffer (i : Nat) : readBuffer (f.slots xs) i = (readBuffer xs i).map (Buffer.map f.word) := by
  simp only [readBuffer,reads]
  cases read xs i <;> cases read xs (i+1) <;> cases read xs (i+2) <;> rfl

private theorem operands_ (op : Kind) : operands (f.slots xs) op = (operands xs op).map (Request.map f.word) := by
  cases op <;> rename_i kind <;> cases kind <;> simp only [operands,reads,buffer]
  all_goals first | rfl |
    (cases readBuffer xs 0 <;> first | rfl | (cases read xs 3 <;> rfl)) |
    (cases read xs 0 <;> first | rfl | (cases read xs 1 <;> rfl) | (cases readBuffer xs 1 <;> rfl))

theorem mapped (q : Question W V) (checked : decode q = some r) :
    decode (question f q) = some (r.map f.word) := by
  obtain ⟨op,seen,more⟩ := Option.bind_eq_some.mp checked
  have got : kind (question f q) = some op := seen
  have params : (question f q).modes = q.modes := rfl
  unfold decode
  rw [got,params]
  by_cases ok : q.modes = op.modes
  · simp [ok,guard,Option.bind,bind] at more ⊢
    change operands (f.slots q.args) op = _
    rw [operands_,more]; rfl
  · simp [ok,guard,Option.bind,bind] at more <;> cases more

theorem answered (r : Request W) (v : Reply W) :
    answer (f.slots xs) (r.map f.word) (v.map f.word) = (answer xs r v).map f.result := by
  cases r <;> cases v <;> rfl

end Vive.C.Sync.Lock
