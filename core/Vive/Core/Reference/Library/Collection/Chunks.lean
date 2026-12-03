-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Rows
import Vive.Core.Reference.Library.Collection.Handle

/-! Two-ended chunk iterators, their fixed or pending short run,
    and owning counterparts that return the original allocation. -/
namespace Vive.Core.Reference.Library.Collection

namespace Chunks
open Sequence (view buffer)
open Rows (width rem floor)
structure Token (α : Type) where
  first : α
  stop : α
  size : α
  short : α
  count : α
  reverse : α
def current : Token Scalar := ⟨arg "first",arg "stop",width,arg "short",arg "count",arg "reverse"⟩
def Token.terms (c : Token Scalar) := tuple [bits c.first,bits c.stop,bits c.size,bits c.short,bits c.count,bits c.reverse]
def sign (back : Bool) : Scalar := if back then 1 else 0
def extra (n : Scalar) : Tree Scalar := .branch (.cmp .eq (rem n) 0) (.leaf 0) (.leaf 1)
def start (n : Scalar) (back exact_ : Bool) : Tree (Token Scalar) :=
  if exact_ then .leaf ⟨if back then rem n else 0,if back then n else n-rem n,width,rem n,floor n,sign back⟩
  else (extra n).bind fun e => .leaf ⟨0,n,width,rem n,floor n+e,sign back⟩
def shared (back exact_ : Bool) := readOnly [store view,bits width] 1 <|
  .branch (.cmp .eq width 0) no ((start (length view) back exact_).bind (fun t => yes [t.terms]))
def wrap (b : Token Scalar) (exact_ : Bool) (first count : Scalar) :=
  let whole := tuple [store buffer,b.terms]
  if exact_ then tuple [whole,bits first,bits count] else whole
def own (n : Scalar) (t : Token Scalar) (back exact_ : Bool) :=
  let inner := if exact_ then {t with short:=0} else t
  wrap inner exact_ (if back then 0 else n-rem n) (rem n)
def owned (back exact_ : Bool) : Contract :=
  let args := [some (store buffer),some (bits width),none]
  let n := length buffer
  let result := (start n back exact_).bind fun t => success [none,bits width,own n t back exact_]
  ⟨args,.branch (.cmp .eq width 0) (refuse args) result⟩

def args := [store view,current.terms]
def reserve (exact_ : Bool) := wrap current exact_ (arg "remainder") (arg "length")
def left := Sequence.count args current.count
def lengthMut (exact_ : Bool) := Sequence.count [(reserve exact_).ref] current.count
def close (exact_ : Bool) := Handle.transfer (reserve exact_) (store buffer)
def remainder := readOnly args 1 <|
  let rest (i : Scalar) := Sequence.openAt view i current.short (yes [part view i current.short])
  .branch (.cmp .eq current.reverse 0) (rest (length view-current.short)) (rest 0)

def size (back exact_ : Bool) : Tree Scalar :=
  let n := current.stop-current.first
  let pick (val : Scalar) : Tree Scalar := if back && !exact_ then
    .branch (.cmp .eq current.short 0) (.leaf val) (.leaf current.short) else .leaf val
  .branch (.cmp .lt n width) (pick n) (pick width)
def range (atLeft : Bool) (n : Scalar) := if atLeft then current.first else current.stop-n
def update (atLeft : Bool) (n : Scalar) : Token Scalar :=
  if atLeft then {current with first:=current.first+n} else {current with stop:=current.stop-n}
def after (atLeft back exact_ last : Bool) (n : Scalar) :=
  let short := if exact_ || !(back || last) then current.short else 0
  {update atLeft n with short,count:=current.count-1}
def input := [some (store view),some current.terms,none]
def publish (atLeft back exact_ : Bool) (n : Scalar) :=
  let first := range atLeft n
  let step (last : Bool) := success (fill [store view,(after atLeft back exact_ last n).terms,part view first n])
  Adapter.Diagram.branch (Question.range view first n)
    (.branch (.cmp .eq (current.count-1) 0) (step true) (step false)) (refuse input)
def next (back exact_ : Bool) : Contract :=
  let ready := (size back exact_).bind fun n =>
    .branch (.cmp .eq (current.reverse ^^^ sign back) 0) (publish true back exact_ n) (publish false back exact_ n)
  ⟨input,.branch (.cmp .eq current.count 0) (refuse input) ready⟩
end Chunks

end Vive.Core.Reference.Library.Collection
