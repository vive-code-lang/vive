-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Allocation.Bundle

/-! Compound constructors describe preflight, allocation order and
    publication as independent operations. A denied request returns
    the original public slots after settling its acquired prefix. -/
namespace Vive.Core.Reference.Library.Collection

namespace Construction
open Bundle (Want)
def width := arg "capacity"
def input := [none,some (bits width)]
def zero := bits 0
def denied := refuse input
def mark (k : Kind) (n : Scalar) (stamp := 0) : Term := .atom (.acquired (.fresh k n) stamp)
def wrap (boxed : Bool) (x : Term) := if boxed then tuple [x] else x
def output (v : Term) := fill [v,bits width]

/-- Put the capacity before the owner on both exits of a two-slot constructor.
    All questions and allocation effects stay in order. -/
def resultLast (c : Contract) : Contract :=
  ⟨c.input.reverse,c.result.bind fun o => .leaf {o with fields := o.fields.reverse}⟩

def vector (heap : Bool) := Bundle.contract input (output (wrap heap (mark .buffer width))) [⟨.buffer,width⟩]
def limit : Scalar := 9223372036854775807

namespace EmptyDeque
def plan := Bundle.contract [none] (fill [tuple [mark .sparse 0,bits 0]]) [⟨.sparse,0⟩]
def result (r : Input) : Adapter.Call :=
  ⟨#[none],r.mem,r.policy,0,true,#[some (.record [.indexed 0 #[],.word 0])],r.mem⟩
theorem exact (r) : plan.spec r = result r := by
  rw [plan,Bundle.exact]; rfl
end EmptyDeque

namespace Linked
def words := width+width
def want : List Want := [⟨.owner,words⟩,⟨.sparse,width⟩]
def record := tuple [mark .sparse width 1,mark .owner words,zero,zero,zero,zero]
def alloc := Bundle.contract input (output record) want
def init : Contract := ⟨input,.branch (.cmp .le width limit) alloc.result denied⟩
end Linked

namespace Tree
def products (n : Scalar) := (n >>> (2 : Scalar))+3
def words (n : Scalar) := Adapter.Formula.binary .mul (products n) 20
def bound : Scalar := 922337203685477580
def want (width count : Scalar) : List Want := [⟨.owner,count⟩,⟨.owner,width⟩,⟨.sparse,width⟩]
def record (cap count : Scalar) (nonempty : Bool) :=
  tuple [mark .owner count,mark .sparse cap 2,mark .owner cap 1,
    bits (if nonempty then 20 else 0),bits (if nonempty then 40 else 0),zero,zero,zero]
def alloc (boxed : Bool) (cap : Scalar) (pos : Bool) :=
  let n := if pos then words cap else 0
  Bundle.contract input (output (wrap boxed (record cap n pos))) (want cap n)
def branch (boxed : Bool) (cap : Scalar) :=
  Adapter.Diagram.branch (Question.cmp .eq cap 0) (alloc boxed cap false).result <|
    .branch (.cmp .le (products cap) bound) (alloc boxed cap true).result denied
def init (set : Bool) : Contract := ⟨input,.branch (.cmp .lt width 4) (alloc set 4 true).result (branch set width)⟩
end Tree

namespace Text
def padded (n : Scalar) := n+7
def align (n : Scalar) := padded n &&& (18446744073709551608 : Scalar)
def check (n : Scalar) (ok bad : Collection.Tree Outcome) :=
  Adapter.Diagram.branch (Question.cmp .lt limit n) bad ok
def inputs (empty : Bool) := if empty then [] else fill [bits width]
def cap (empty : Bool) : Scalar := if empty then 0 else width
def args (empty : Bool) := inputs empty ++ [none]
def record (boxed : Bool) (n : Scalar) (src : Term) := wrap boxed (tuple [src,bits n])
def create (boxed empty : Bool) :=
  let n := cap empty
  let val := record boxed n (mark .buffer (align n))
  Bundle.contract (args empty) (inputs empty ++ fill [val]) [⟨.buffer,align n⟩]
def init (boxed empty : Bool) : Contract :=
  if empty then create boxed empty else ⟨args empty,check (cap empty) (create boxed empty).result (refuse (args empty))⟩
end Text

namespace Row
def row := arg "rowWidth"
def shape := tuple [bits row]
def cells := Adapter.Formula.binary .mul row width
def args := [some shape,some (bits width),none]
def out := tuple [mark .buffer cells,shape,zero]
def create := Bundle.contract args [none,bits width,out] [⟨.buffer,cells⟩]
def init : Contract := ⟨args,.branch (.cmp .eq (Adapter.Formula.binary .mulHi row width) 0) create.result (refuse args)⟩
end Row
end Construction

end Vive.Core.Reference.Library.Collection
