-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Boundary.Contract
import Vive.Core.Reference.Library.Collection.Delegate

/-! Static contracts for bidirectional splitting with an
    optional piece limit. The delimiter is excluded from
    both the emitted interval and the remaining interval. -/
namespace Vive.Core.Reference.Library.Collection

namespace Separator

namespace Plan
open Sequence (view)
open Boundary.Plan (vals)
def source := store view
def lo := arg "lo"
def hi := arg "hi"
def left := arg "left"
def reverse := arg "rev"
def cap := arg "cap"
def pos := arg "pos"
def back := arg "back"
def hit := arg "matched"
def answer := arg "choice"
def bit (b : Bool) : Scalar := if b then 1 else 0
def bounds (a z n r c : Scalar) := vals [a,z,n,r,c]
def inner (a z n : Scalar) := bounds a z n reverse cap
def data := inner lo hi left
def iter := tuple [data]
def scan (p d h : Scalar) := tuple [data,bits p,bits d,bits h]
def probe (i : Scalar) := tuple [data,bits i,bits back]
def current := scan pos back hit
def flag (other : Bool) := Adapter.Formula.binary .xor reverse (bit other)
def arg_ (cap : Bool) := if cap then left else 1
def from_ (rev capped : Bool) := tuple [bounds 0 (length view) (arg_ capped) (bit rev) (bit capped)]
def start (r c : Bool) := readOnly (if c then [source,bits left] else [source]) 1 (yes [from_ r c])
def on (term test : Scalar) (a b : Tree Outcome) := Adapter.Diagram.branch (Question.cmp .eq term test) a b
def dir (f : Bool→Tree Outcome) := on back 0 (f false) (f true)
def last (yes no : Tree Outcome) := on left 1 (on cap 1 yes no) no
def bound (b : Bool) := if b then lo else hi
def target (b : Bool) := if b then pos-1 else pos
def begin_ (other : Bool) : Contract :=
  let args := [some source,some iter,none]
  let d := flag other
  let next := fun p=>success [source,none,scan p d 0]
  ⟨args,on left 0 (refuse args) (on d 0 (next lo) (next hi))⟩
def args : List (Option Term) := [source,current,none,none]
def bad := refuse args
def lent (b : Bool) := success [source,none,probe (target b),Sequence.loan view (target b)]
def ask := Contract.mk args <| on hit 1 bad (last bad (dir fun d =>
  on pos (bound d) bad (.branch (.has view (target d)) (lent d) bad)))
def advance (b : Bool) := if b then pos else pos+1
def answered (p h : Scalar) := success [source,none,bits answer,scan p back h]
def respond : Contract := ⟨[source,probe pos,bits answer,none],dir fun b=>on answer 0 (answered (advance b) 0) (answered pos 1)⟩
def slice (a z u v n : Scalar) := Adapter.Diagram.branch (Question.range view a (z-a))
  (success [source,none,tuple [inner u v n],part view a (z-a)]) bad
def separated (d : Bool) := if d then slice (pos+1) hi lo pos (left-cap) else slice lo pos (pos+1) hi (left-cap)
def whole := slice lo hi hi hi 0
def finish := Contract.mk args (on hit 1 (dir separated) (last whole (dir fun d=>on pos (bound d) whole bad)))
end Plan
end Separator

end Vive.Core.Reference.Library.Collection
