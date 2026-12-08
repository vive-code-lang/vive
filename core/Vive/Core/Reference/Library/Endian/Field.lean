-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Endian.Slots

/-! Loads read an in-range byte relative to the lent view. Each
    successful store advances the symbolic memory by one digit
    at the physical position required by the format. -/
namespace Vive.Core.Reference.Library.Endian

open Adapter
private theorem length_ (x : Input t) (f : Frame) (h : f.object? i=some ()) :
    let e := env s t x
    runOp policy (e.slots f) m (.len j i) = .ok ⟨true,e.slots (f.set! j (.word (.ref .len))),m⟩ := by
  have given : liveAt ((env s t x).slots f) i = .ok (.byteView x.val.view) := (env s t x).held h
  dsimp only; rw [runOp,readLength,given,Env.put]; rfl
private theorem view (x : Input t) (f : Frame) (h : f.object? i=some ()) :
    readByteView ((env s t x).slots f) i = .ok x.val.view := by
  have given : liveAt ((env s t x).slots f) i = .ok (.byteView x.val.view) := (env s t x).held h
  rw [readByteView,given]; rfl

private theorem load (x : Input (.run w b)) (s : Format) (f : Frame) (h : f.object? i=some ())
    (a : f.number? j=some (.lit p)) (lt : p.toNat < size w) :
    let e := env s (.run w b) x
    runOp policy (e.slots f) (e.memory 0) (.byteLoad dst i j .u8) =
      .ok ⟨true,e.slots (f.set! dst (.word (.ref (.octet p.toNat)))),e.memory 0⟩ := by
  have pos : p.toNat < x.val.view.length := Nat.lt_of_lt_of_le lt (room x)
  have arg : readArg ((env s _ x).slots f) j = .ok p.toNat.toUInt64 := by
    rw [show p.toNat.toUInt64 = p from UInt64.ofNat_toNat]; exact (env s _ x).arg a
  dsimp only; rw [Bytes.load x.val.sized pos (view x f h) arg,Env.put]; rfl

private theorem store (x : Input (.run w b)) (s : Format) (f : Frame) (h : f.object? i=some ())
    (a : f.number? j=some (.lit (index s (size w) m).toUInt64)) (c : f.number? k=some (.ref (.digit m))) (lt : m<size w) :
    let e := env s (.run w b) x
    runOp policy (e.slots f) (e.memory m) (.byteStore i j k .u8) = .ok ⟨true,e.slots f,e.memory (m+1)⟩ := by
  let e := env s (.run w b) x
  let r := x.val
  have at_ : index s (size w) m < r.view.length := Nat.lt_of_lt_of_le (inside s lt) (room x)
  have arg : readArg (e.slots f) j = .ok (index s (size w) m).toUInt64 := e.arg a
  have val : readArg (e.slots f) k = .ok (digit r.x m).toUInt64 := e.arg c
  dsimp only; rw [Bytes.store r.sized at_ (view x f h) arg val r.external,←run_width x]; rfl

def primitive (s : Format) (t : Route) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (env s t) op f m) :=
  match t,op,m with
  | _,.len j i,m => if h : f.object? i=some () then
      some ⟨true,f.set! j (.word (.ref .len)),m,fun x => length_ x f h⟩ else none
  | .run w _,.byteLoad dst i j .u8,0 =>
    match a : f.number? j with
    | some (.lit p) => if h : f.object? i=some () ∧ p.toNat<size w then
        some ⟨true,f.set! dst (.word (.ref (.octet p.toNat))),0,fun x => load x s f h.1 a h.2⟩ else none
    | _ => none
  | .run w _,.byteStore i j k .u8,m =>
    if h : f.object? i=some () ∧ f.number? j=some (.lit (index s (size w) m).toUInt64) ∧
        f.number? k=some (.ref (.digit m)) ∧ m<size w then
      some ⟨true,f,m+1,fun x => store x s f h.1 h.2.1 h.2.2.1 h.2.2.2⟩ else none
  | _,_,_ => none

end Vive.Core.Reference.Library.Endian
