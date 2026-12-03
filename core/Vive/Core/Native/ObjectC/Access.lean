-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Execution

namespace Vive.Core.Native.ObjectC
open Reference
open C.Objects (Inputs View Command)
open C.Scalar (Place)
open ScalarC (homes)
variable {env : Inputs Value} {m : Memory} {v : View} {i : UInt64}

/-- A physical descriptor and index loaded from the selected worker
    lvalues. These witnesses precede the object operation. -/
structure Addressed (e : Emitter) (env : Inputs Value) (slot : Nat) (arg : Arg) (v : View) (i : UInt64) : Prop where
  view : ((homes e).place slot).bind env.descriptor = some v
  index : ((homes e).arg arg).bind env.word = some i

def Supplied (e : Emitter) (env : Inputs Value) (src : Nat) (s : ObjectShape) (x : Value) :=
  ∃ p, (homes e).place src = some p ∧ Incoming env p s x

def Certificate.run (c : Certificate e op y n text) (env : Inputs Value) (m : Memory) :=
  C.Objects.execText c.ctx text env m.regions

theorem Certificate.run_eq (c : Certificate e op y n text) :
    c.run env m = (expected (homes e) op y n c.whole).bind (Command.exec env m.regions) := by
  unfold run C.Objects.execText
  rw [c.recovered,c.agrees]

theorem Certificate.destination (c : Certificate e op y n text) : ((homes e).place op.destination).isSome := by
  have h := c.agrees
  cases o : (homes e).place op.destination
  · cases op <;> simp only [ObjectOp.destination] at o <;>
      simp [expected,o,bind,Option.bind_eq_some] at h
  · rfl

theorem Certificate.load (c : Certificate e (.read d a idx s) y n text)
    (access : Addressed e env a idx v i) (place : (homes e).place d = some p) :
    c.run env m = C.Objects.read m.regions p v i s.layout.size (copies c.whole s) (block s).checks y n env.uninitialized := by
  obtain ⟨_,home,view⟩ := Option.bind_eq_some.mp access.view
  obtain ⟨_,at_,arg⟩ := Option.bind_eq_some.mp access.index
  rw [c.run_eq]
  simp only [expected,home,at_,place,bind,pure,Option.bind,Command.exec,view,arg]

theorem Certificate.inspect (c : Certificate e (.project d a idx pr) y n text)
    (access : Addressed e env a idx v i) (place : (homes e).place d = some p) :
    c.run env m = C.Objects.project m.regions p v i pr.parent.layout.size (block pr.parent).checks pr.offset pr.count y n := by
  obtain ⟨_,home,view⟩ := Option.bind_eq_some.mp access.view
  obtain ⟨_,at_,arg⟩ := Option.bind_eq_some.mp access.index
  rw [c.run_eq]
  simp only [expected,home,at_,place,bind,pure,Option.bind,Command.exec,view,arg]

theorem Certificate.push (c : Certificate e (.write a idx src s) y n text)
    (access : Addressed e env a idx v i) (place : (homes e).place src = some p) :
    c.run env m = C.Objects.write m.regions v i s.layout.size (block s).moves (fun _ => env.bytes p (stage s)) y n := by
  obtain ⟨_,home,view⟩ := Option.bind_eq_some.mp access.view
  obtain ⟨_,at_,arg⟩ := Option.bind_eq_some.mp access.index
  rw [c.run_eq]
  simp only [expected,home,at_,place,bind,pure,Option.bind,Command.exec,view,arg]

end Vive.Core.Native.ObjectC
