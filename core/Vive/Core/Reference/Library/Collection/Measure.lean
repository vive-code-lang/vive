-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

inductive Measure where | len | cap | slen | scap
def Measure.valid (k : Form) (shared : Bool) : Measure → Bool
  | .len => k.erased=.buffer || k=.compact || k=.owner || ((k.erased=.slice || k=.span || k=.bytes) && !shared)
  | .cap => k.erased=.buffer
  | .slen | .scap => k=.sparse
def Measure.term (s : Source) : Measure → Scalar
  | .len | .slen => length s | .cap | .scap => capacity s
def Measure.count (d : Store k) : Measure → Nat
  | .len | .slen => Store.len d | .cap | .scap => Store.cap d
def Measure.op (dst src : Nat) : Measure → Op
  | .len => .len dst src | .slen => .slen dst src | .cap => .capacity dst src | .scap => .scap dst src

theorem Measure.measure (z : Measure) {d : Store k} (h : z.valid k shared)
    (e : liveAt slots src = .ok (held shared (Store.raw d))) :
    runOp policy slots m (z.op dst src) = .ok ⟨true,slots.set! dst (word (z.count d).toUInt64),m⟩ := by
  cases z <;> cases k <;> cases shared <;> try contradiction
  all_goals simp only [op,runOp,readLength,readBuffer,readIndexed,e,held,Store.raw,Store.slice,
    Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure]; rfl

private def metric (z : Measure) (l : Located f src) : Slot := .word (z.term l.source).asNumber
private theorem scalar (z : Measure) (l : Located f src) (x : Given b) :
    (world b x).value (metric z l)=word (z.count (x.val.store l.source)).toUInt64 := by cases z <;> rfl
def Measure.inspect? (z : Measure) (b : Branch c) (dst src : Nat) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (world b) (z.op dst src) f m) := do
  let l ← locate? f src
  if h : z.valid l.source.kind l.shared then
    return ⟨true,f.set! dst (metric z l),m,fun x => by
      dsimp only
      rw [Adapter.Env.put,scalar z l x]
      exact z.measure h (l.live x)⟩
  none
def measure? (b : Branch c) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world b) op f m) :=
  match op with
  | .len j i => Measure.len.inspect? b j i f m | .capacity j i => Measure.cap.inspect? b j i f m
  | .slen j i => Measure.slen.inspect? b j i f m | .scap j i => Measure.scap.inspect? b j i f m
  | _ => none

end Vive.Core.Reference.Library.Collection
