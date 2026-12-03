-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scalars

/-!
A static byte literal supplies an immutable descriptor whose extent
is its explicit C length. A guarded access either reads one unsigned
octet or takes the refusal edge. An unchecked access requires the index
to be within the descriptor.
-/
namespace Vive.C.Service.Body

def view (a : Active) (src : Nat) : Option (Array UInt8) := do
  let .bytes data ← get a.world a.frame src | none
  return data

def ByteOp.run (a : Active) : ByteOp → Option Status
  | .length src dst next => do
    let data ← view a src
    return a.jump (← set a.world a.frame dst (.word data.size.toUInt64)) next
  | .load src dst index yes no => do
    let data ← view a src
    let at_ ← eval a.frame a.world index
    let some byte := data[at_.toNat]? | return a.jump a.world (← no)
    return a.jump (← set a.world a.frame dst (.word byte.toUInt64)) yes

theorem ByteOp.load_ok (located : view a src = some bytes) (value : eval a.frame a.world index = some i)
    (read : bytes[i.toNat]? = some b) :
    (ByteOp.load src dst index yes no).run a =
      (set a.world a.frame dst (.word b.toUInt64)).map (fun w => a.jump w yes) := by
  simp [run,located,value,read,Option.map_eq_bind,_root_.Function.comp_def]

theorem ByteOp.load_refused (located : view a src = some bytes) (value : eval a.frame a.world index = some i)
    (large : bytes.size ≤ i.toNat) :
    (ByteOp.load src dst index yes (some no)).run a = some (a.jump a.world no) := by
  have missing : bytes[i.toNat]? = none := getElem?_neg bytes i.toNat (by omega)
  simp [run,located,value,missing]

end Vive.C.Service.Body
