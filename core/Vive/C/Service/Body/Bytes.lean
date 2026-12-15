-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scalars
import Vive.C.Service.Body.Objects.Bulk

/-!
A byte window may come from a literal or a descriptor in typed storage.
A guarded load outside the window takes the refusal edge. Reading an
inaccessible octet inside the window stops the proof.
-/
namespace Vive.C.Service.Body

structure ByteView where
  size : Nat
  read : Nat → Option UInt8

def view (a : Active) (src : Nat) : Option ByteView := do
  match ← get a.world a.frame src with
  | .bytes data => return ⟨data.size,fun i => data[i]?⟩
  | .stored ty bs =>
    let ts := a.frame.fn.types
    let v ← Storage.decode ts ty bs
    let n ← (← v.field ts "len").asNat
    let p ← Objects.fieldPointer ts v .u8 true
    return ⟨n,fun i => do
      return (← (← Objects.load ts a.world (← p.index ts i)).asWord).toUInt8⟩
  | _ => none

def ByteOp.run (a : Active) : ByteOp → Option Status
  | .length src dst next => do
    let data ← view a src
    return a.jump (← set a.world a.frame dst (.word data.size.toUInt64)) next
  | .load src dst index yes no => do
    let data ← view a src
    let at_ ← eval a.frame a.world index
    if data.size ≤ at_.toNat then return a.jump a.world (← no)
    let byte ← data.read at_.toNat
    return a.jump (← set a.world a.frame dst (.word byte.toUInt64)) yes

theorem ByteOp.load_ok (located : view a src = some bytes) (value : eval a.frame a.world index = some i)
    (bound : i.toNat < bytes.size) (read : bytes.read i.toNat = some b) :
    (ByteOp.load src dst index yes no).run a =
      (set a.world a.frame dst (.word b.toUInt64)).map (fun w => a.jump w yes) := by
  simp [run,located,value,Nat.not_le.mpr bound,read,Option.map_eq_bind,_root_.Function.comp_def]

theorem ByteOp.load_refused (located : view a src = some bytes) (value : eval a.frame a.world index = some i)
    (large : bytes.size ≤ i.toNat) :
    (ByteOp.load src dst index yes (some no)).run a = some (a.jump a.world no) := by
  simp [run,located,value,large]

end Vive.C.Service.Body
