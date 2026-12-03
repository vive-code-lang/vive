-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Iterator

/-! An iterator over overlapping windows retains the next and last
    exclusive starting positions and the requested width. -/
namespace Vive.Core.Reference.Library.Collection

namespace Sliding
open Sequence (view)
open Iterator (low high)
def width := arg "width"
def len := length view
def count := len-width+1
def token (a b : Scalar) := tuple [bits a,bits b,bits width]
def create := readOnly [store view,bits width] 1 <|
  .branch (.cmp .lt 0 width)
    (.branch (.cmp .le width len) (yes [token 0 count]) (yes [token 0 0])) no
def size := Sequence.count [store view,token low high] (high-low)
def frame_ (a b : Scalar) (val : Option Term) := [some (store view),some (token a b),val]
def initial := frame_ low high none
def atEnd (back : Bool) := if back then high-1 else low
def advance (back : Bool) (x : Scalar) (res : Term) :=
  if back then frame_ low x res else frame_ (x+1) high res
def step (back : Bool) : Contract :=
  let i := atEnd back
  let ok := success (advance back i (part view i width))
  let bad := refuse initial
  ⟨initial,.branch (.cmp .lt low high) (.branch (.range view i width) ok bad) bad⟩
end Sliding

end Vive.Core.Reference.Library.Collection
