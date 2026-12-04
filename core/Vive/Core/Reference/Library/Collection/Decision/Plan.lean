-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Sequence
import Vive.Core.Reference.Library.Collection.Delegate

/-! Each probe lends the original middle resident. A valid
    reply consumes the pending role. An invalid order code
    retains the pending role for correction. -/
namespace Vive.Core.Reference.Library.Collection

namespace Decision

namespace Plan
def src := Sequence.view
def data := store src
def size := length src
def base := arg "base"
def rem := arg "remaining"
def hit := arg "found"
def mid := arg "middle"
def order := arg "answer"
def half := Adapter.Formula.binary .shr rem 1
def middle := base+half
def loan := Sequence.loan src middle
def role (a b c : Scalar) := tuple [bits a,bits b,bits c]
def scan := role base rem hit
def pending := role base mid rem
def start := readOnly [data] 1 (yes [role 0 size 0])
def probe : Contract :=
  let args := [some data,some scan,none,none]
  let no := refuse args
  let lend n := success [data,none,role base middle n,loan]
  ⟨args,.branch (.cmp .eq rem 0) no (.branch (.has src middle) (.branch (.cmp .eq half 0) (lend 0) (lend (rem-half))) no)⟩
def responded (a b : Scalar) := success [data,none,bits order,role a rem b]
def last (matched : Scalar) := Adapter.Diagram.branch (Question.cmp .eq order 0) (responded (base+1) matched) (responded base matched)
def next := Adapter.Diagram.branch (Question.cmp .eq rem 0)
  (.branch (.cmp .eq order 1) (last 1) (last 0)) (.branch (.cmp .lt order 2) (responded mid 0) (responded base 0))
def input : List (Option Term) := [data,pending,bits order,none]
def answer : Contract := ⟨input,.branch (.cmp .le order 2) next (refuse input)⟩
def partition : Contract :=
  let left := responded base 0
  ⟨input,.branch (.cmp .eq order 0) (.branch (.cmp .eq rem 0) left left)
    (.branch (.cmp .eq rem 0) (responded (base+1) 0) (responded mid 0))⟩
def reply (part : Bool) := if part then partition else answer
def result : Contract :=
  let args := [some data,some scan,none,none]
  ⟨args,.branch (.cmp .eq rem 0) (success [data,none,bits base,bits hit]) (refuse args)⟩
end Plan
end Decision

end Vive.Core.Reference.Library.Collection
