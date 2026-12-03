-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Iterator

/-! One-sided endpoints and owning mutable windows. Close returns
    original storage and the precise unvisited interval. -/
namespace Vive.Core.Reference.Library.Collection

namespace Take
open Sequence (buffer low high)
def range (tag : UInt64) := readOnly [bits (arg "at")] 1 (yes [tuple [bits (.lit tag),bits (arg "at")]])
def token (a b : Scalar) := tuple [store buffer,tuple [bits a,bits b]]
def len := length buffer
def args := [some (store buffer),some (bits low),some (bits high),none]
def create : Contract :=
  let ok := success [none,some (bits low),some (bits high),some (token low high)]
  let bad := refuse args
  ⟨args,.branch (.cmp .le low high) (.branch (.cmp .le high len) ok bad) bad⟩
def whole : Contract :=
  let args := [some (store buffer),none]
  ⟨args,.branch (.cmp .le 0 len) (success [none,some (token 0 len)]) (refuse args)⟩
def size := Sequence.count [token low high] (high-low)
def close : Contract := ⟨[some (token low high),none,none,none],success [none,store buffer,bits low,bits high]⟩
end Take

end Vive.Core.Reference.Library.Collection
