-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Load

/-! A symbolic packed write records the complete field and location
    in the ordered effect trace when successful. -/
namespace Vive.Core.Reference.Library.Collection

namespace Packed
open Adapter (Formula)
variable {c : Contract} {b : Branch c}
structure Prepared (f : Frame) (dst : Nat) (i val : Arg) (layout : ByteLayout) where
  request : FieldWrite
  effect : ∀ {c : Contract} {b : Branch c} (x : Given b) pol m,
    let ok := request.ready x.val
    let args := (world b x).slots f
    runOp pol args m (.byteStore dst i val layout) = .ok ⟨ok,args,if ok then request.apply x.val m else m⟩
def prepare? (f : Frame) (dst : Nat) (i val : Arg) (layout : ByteLayout) : Option (Prepared f dst i val layout) := do
  let l ← locate? f dst
  if view : Load.byteStore l then
    let ⟨offset,h⟩ ← Adapter.Reader.number f i
    let ⟨data,read⟩ ← Adapter.Reader.number f val
    let req := FieldWrite.mk l.source (Formula.get offset) (Formula.get data) layout
    return ⟨req,fun x _ _ => store (Load.bytes x l view).1 (wordValue x h) (wordValue x read)⟩
  none

def effect? (b : Branch c) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world b) op f m) :=
  match op with
  | .byteStore dst i v layout => do
    let t ← prepare? f dst i v layout
    let ⟨ok,h⟩ ← ask b (.writable t.request)
    if yes : ok then
      if next_ : b.out.trace[m]?=some (.write t.request) then
        return ⟨true,f,m+1,fun x => by
          have allowed : t.request.ready x.val := (h x).trans yes
          dsimp only; rw [t.effect x,allowed,follow x next_]; rfl⟩
      none
    else
      return ⟨false,f,m,fun x => by
        have denied : t.request.ready x.val=false := (h x).trans (Bool.eq_false_iff.mpr yes)
        dsimp only; rw [t.effect x,denied]; rfl⟩
  | _ => none
end Packed

end Vive.Core.Reference.Library.Collection
