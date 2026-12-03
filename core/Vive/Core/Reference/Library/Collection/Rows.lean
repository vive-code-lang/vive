-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Iterator

/-! A row descriptor divides a window into complete equal-width rows
    and a fixed remainder. Reverse partition puts the remainder first. -/
namespace Vive.Core.Reference.Library.Collection

namespace Rows
open Sequence (view)
def width := arg "width"
def len := length view
def floor (n : Scalar) := compute .quotient n width
def rem (n : Scalar) := compute .remainder n width
def covered := len-rem len
def offset (back : Bool) : Scalar := if back then rem len else 0
def residual (back : Bool) : Scalar := if back then 0 else covered
def shape (count : Scalar) := tuple [bits width,bits count]
def token (at_ n : Scalar) := tuple [bits at_,shape n]
def args := [store view,bits width]
def create (back : Bool) : Contract :=
  let rows := token (offset back) (floor len)
  let rest := part view (residual back) (rem len)
  readOnly args 2 <| .branch (.cmp .eq width 0) no <| Sequence.openAt view (residual back) (rem len)
    (yes (if back then [rest,rows] else [rows,rest]))

def count := arg "count"
def first := arg "base"
def pos := arg "index"
def start := first + Adapter.Formula.binary .mul pos width
def shapeLen := Sequence.count [(shape count).ref] count
def handle := token first count
def length_ := Sequence.count [store view,handle] count
def input := [store view,handle,bits pos]
def get := readOnly input 1 <| .branch (.cmp .lt pos count) (Sequence.openAt view start width (yes [part view start width])) no
end Rows

end Vive.Core.Reference.Library.Collection
