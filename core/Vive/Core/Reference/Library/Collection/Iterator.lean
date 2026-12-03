-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Sequence

/-! Borrowed iterators record a half-open interval in the input.
    Each successful step returns a loan from the original receiver and
    advances one endpoint. Skipping past the end exhausts the window. -/
namespace Vive.Core.Reference.Library.Collection

namespace Iterator
open Sequence (view buffer root loan)

structure Kind where
  source : Source
  receiver : Term
  wrapped : Bool := false
def slice : Kind := ⟨view,store view,false⟩
def vector : Kind := ⟨buffer,(store buffer).ref,false⟩
def heap : Kind := ⟨buffer,(tuple [store buffer]).ref,true⟩

def token (k : Kind) (a b : Scalar) :=
  let t := tuple [bits a,bits b]
  if k.wrapped then tuple [t] else t
def low := arg "front"
def high := arg "stop"
def left := high-low
def pos (k : Kind) := token k low high
def args (k : Kind) := [k.receiver,pos k]

def create (k : Kind) := readOnly [k.receiver] 1 (yes [token k 0 (length k.source)])
def size (k : Kind) := Sequence.count (args k) left
def clone (k : Kind) := readOnly (args k) 1 (yes [pos k])
def rest (k : Kind) := readOnly (args k) 1 (Sequence.openAt k.source low left (yes [part k.source low left]))

def frame_ (k : Kind) (nth : Bool) (w : Term) (res : Option Term) :=
  fill [k.receiver,w] ++ (if nth then fill [bits (arg "skip")] else []) ++ [res]
def update (k : Kind) (back : Bool) (i : Scalar) :=
  if back then token k low i else token k (i+1) high
def advance (k : Kind) (back nth : Bool) (i : Scalar) : Tree Outcome :=
  .branch (.has k.source i)
    (success (frame_ k nth (update k back i) (loan k.source i)))
    (refuse (frame_ k nth (pos k) none))
def plan (k : Kind) (back nth : Bool) (test : Question) (i : Scalar) (exhausted : Term) : Contract :=
  ⟨frame_ k nth (pos k) none,.branch test (advance k back nth i) (refuse (frame_ k nth exhausted none))⟩
def skip (k : Kind) (back nth : Bool) : Contract :=
  let skip := if nth then arg "skip" else 0
  let i := if back then high-skip-1 else low+skip
  plan k back nth (.cmp .lt skip left) i (token k high high)
def step (k : Kind) (back : Bool) : Contract :=
  plan k back false (.cmp .lt low high) (if back then high-1 else low) (pos k)
end Iterator

end Vive.Core.Reference.Library.Collection
