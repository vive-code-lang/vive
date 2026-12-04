-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Objects.Arrays
import Vive.C.ByteIO

/-! A C memcpy transfers the representation bytes into a possibly
uninitialized object. The next typed read interprets those bytes in
host order. On a little-endian host the big-endian helper reverses
a word of the declared width after its ordinary unsigned conversion. -/
namespace Vive.C.Service.Body.Objects
open Vive.C.Storage (Address Location Data Types Value)

private def collect (ts : Types) (w : World) : Nat → Address → Nat → Data → Option Data
  | _,_,0,acc => some acc
  | k+1,addr,n,acc => do
    let e ← element w ts addr
    let part := e.data.extract e.offset (e.offset+n)
    guard (part.size > 0)
    collect ts w k (← addr.add part.size) (n-part.size) (acc++part)
  | 0,_,_,_ => none

private def write (ts : Types) (src : Data) : Nat → World → Address → Nat → Option World
  | k,w,addr,i => do
    if i == src.size then return w
    let k+1 := k | none
    let elem ← element w ts addr
    let part := src.extract i (i + (elem.data.size-elem.offset))
    guard (part.size > 0)
    let data ← Storage.patch elem.data elem.offset part
    let w ← put w ts addr.base elem.index data
    write ts src k w (← addr.add part.size) (i+part.size)

def copyBytes (ts : Types) (w : World) (dst src : Location) (n : Nat) (disjoint : Bool) : Outcome := do
  let a := dst.addr
  let b := src.addr
  guard (!dst.readOnly && a.base != .null && b.base != .null && a.pos+n ≤ a.stop && b.pos+n ≤ b.stop)
  if disjoint && a.base == b.base then guard (a.pos+n ≤ b.pos || b.pos+n ≤ a.pos)
  let bytes ← collect ts w n b n #[]
  return (rawPointer a,← write ts bytes n w a 0)

def wordOrder (reverse : Bool) (width : Nat) (v : Value) : Option Value := do
  guard ([16,32,64].contains width)
  let n ← v.asNumber
  if !reverse then return v
  let size := width/8
  let ty ← Scalar.CType.parse? ("uint" ++ toString width ++ "_t")
  return .number (Scalar.converted ty (ByteIO.swap size (ty.pattern n.val)))

end Vive.C.Service.Body.Objects
