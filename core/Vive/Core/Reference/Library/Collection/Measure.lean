-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.StorageMeasure
import Vive.Core.Reference.Library.Collection.Model

/-! Identify owned and borrowed storage in symbolic fields, then
    recover its exact resident count or allocation capacity. -/
namespace Vive.Core.Reference.Library.Collection

variable {c : Contract} {b : Branch c}

def Source.term (s : Source) (shared : Bool) := if shared then (store s).ref else store s
def held (shared : Bool) (v : Value) := if shared then v.reference else v
structure Located (f : Frame) (i : Nat) where
  source : Source
  shared : Bool
  slot : f.slot i = some (source.term shared)
def locate? (f : Frame) (i : Nat) : Option (Located f i) :=
  match h : f.slot i with
  | some (.atom (.source s)) => some ⟨s,false,h⟩
  | some (.ref (.atom (.source s))) => some ⟨s,true,h⟩
  | _ => none

theorem Located.live (t : Located f i) (x : Given b) :
    liveAt ((world b x).slots f) i = .ok (held t.shared (t.source.encode x.val)) := by
  rw [Adapter.Structured.live (symbols b x) t.slot]
  cases t.shared <;> rfl

namespace Measure

def valid (k : Form) (shared : Bool) : StorageMeasure → Bool
  | .len => k.erased=.buffer || k=.compact || k=.owner || ((k.erased=.slice || k=.span || k=.bytes) && !shared)
  | .capacity => k.erased=.buffer
  | .slotsLen | .slotsCapacity => k=.sparse

def term (s : Source) : StorageMeasure → Scalar
  | .len | .slotsLen => length s
  | .capacity | .slotsCapacity => capacity s

def count (d : Store k) : StorageMeasure → Nat
  | .len | .slotsLen => Store.len d
  | .capacity | .slotsCapacity => Store.cap d

theorem measure (z : StorageMeasure) {d : Store k} (h : valid k shared z)
    (e : liveAt slots src = .ok (held shared (Store.raw d))) :
    runOp policy slots m (z.op dst src) = .ok ⟨true,slots.set! dst (word (count d z).toUInt64),m⟩ := by
  cases z <;> cases k <;> cases shared <;> try contradiction
  all_goals simp only [StorageMeasure.op,runOp,readLength,readBuffer,readIndexed,e,held,Store.raw,Store.slice,
    Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure]; rfl

private def metric (z : StorageMeasure) (l : Located f src) : Slot := .word (term l.source z).asNumber

private theorem scalar (z : StorageMeasure) (l : Located f src) (x : Given b) :
    (world b x).value (metric z l)=word (count (x.val.store l.source) z).toUInt64 := by cases z <;> rfl

def inspect? (z : StorageMeasure) (b : Branch c) (dst src : Nat) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (world b) (z.op dst src) f m) := do
  let l ← locate? f src
  if h : valid l.source.kind l.shared z then
    return ⟨true,f.set! dst (metric z l),m,fun x => by
      dsimp only
      rw [Adapter.Env.put,scalar z l x]
      exact measure z h (l.live x)⟩
  none

end Measure

def measure? (b : Branch c) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world b) op f m) :=
  match op with
  | .len j i => Measure.inspect? .len b j i f m
  | .capacity j i => Measure.inspect? .capacity b j i f m
  | .slen j i => Measure.inspect? .slotsLen b j i f m
  | .scap j i => Measure.inspect? .slotsCapacity b j i f m
  | _ => none

end Vive.Core.Reference.Library.Collection
