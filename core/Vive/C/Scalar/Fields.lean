-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.MemberNames
import Vive.C.Scalar.Syntax

/-! Ordered transfers between fields of one C aggregate and its
    neighboring variables. A tag write or test precedes its payload. -/
namespace Vive.C.Scalar
structure FieldRow (α : Type) where
  pack : Bool
  base : α
  first : Nat
  args : List α
  tag : Option Nat
  miss : Option String
  next : String
  deriving DecidableEq, Repr

abbrev Fields := FieldRow Place

namespace Fields
private def field : Action → Option (Bool × Place × String × Place)
  | .assign (.outer (.field p k)) (.load (.outer x)) => some (true,p,k,x)
  | .assign (.outer x) (.load (.outer (.field p k))) => some (false,p,k,x)
  | _ => none

private def transfer [BEq α] (slot : Place → Option α) (head : Action) (tail : List Action) (next : String) : Option (FieldRow α) := do
  let (pack,p,k,v) ← field head
  let base ← slot p
  let initial ← slot v
  let first ← memberIndex? k
  let args ← (tail.zipIdx (first+1)).mapM fun (a,j) => do
    let (write,q,l,x) ← field a
    guard (write == pack && base == (← slot q) && l == memberName j)
    slot x
  return ⟨pack,base,first,initial::args,none,none,next⟩

private def prefix_ : Action → Option (Place × Nat × Option String)
  | .assign (.outer (.field p "tag")) (.literal _ (.ofNat tag)) => some (p,tag,none)
  | .branch (.unary .logicalNot (.binary .eq (.load (.outer (.field p "tag"))) (.literal _ (.ofNat tag)))) no =>
    some (p,tag,some no)
  | _ => none

def readWith [BEq α] (slot : Place → Option α) : Fragment → Option (FieldRow α)
  | ⟨[],head::rest,next⟩ => do
    let some (p,tag,miss) := prefix_ head | transfer slot head rest next
    let p ← slot p
    guard (tag < 256)
    match rest with
    | [] => return ⟨miss.isNone,p,0,[],some tag,miss,next⟩
    | a::tail =>
      let row ← transfer slot a tail next
      guard (row.pack == miss.isNone && row.base == p)
      return {row with tag := some tag, miss}
  | _ => none

def read : Fragment → Option Fields := readWith some
end Fields
end Vive.C.Scalar
