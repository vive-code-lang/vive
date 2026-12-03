-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Handle

/-! A shared step follows the link at the chosen end, borrows the
    current item and advances its end of the common count. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Code
open Adapter (Diagram Formula)
def rows : Source := ⟨.sparse,"entries"⟩
def links : Source := ⟨.owner,"links"⟩
def head := arg "first"
def tail := arg "last"
def top := arg "top"
def free := arg "free"
def arena (cells links : Term) := tuple [cells,links,bits head,bits tail,bits top,bits free]
def list := arena (store rows) (store links)
def cursor (v : Term) (node : Scalar) := tuple [v,bits node]
def current := arg "node"
def forward := arg "front"
def backward := arg "back"
def left := arg "left"
def triple (a b n : Scalar) := [a,b,n].map bits
def iter := tuple (triple forward backward left)
def args := [some list.ref,some iter,none]
def create := readOnly [list.ref] 1 (yes [tuple (triple head tail (length rows))])
def size := Sequence.count [list.ref,iter] left
def address (node : Scalar) (rev : Bool) := ((node-1) <<< (1 : Scalar))+(if rev then 0 else 1)
def near (node : Scalar) (rev : Bool) := compute (.word links) (address node rev) 0
def advance (rev : Bool) (n : Scalar) := tuple <| triple (if rev then forward else n) (if rev then n else backward) (left-1)
def read (node : Scalar) (hit : Term → Tree α) (miss : Tree α) :=
  Diagram.branch (Question.cmp .eq node 0) miss (.branch (.has rows (node-1)) (hit (Sequence.loan rows (node-1))) miss)
def side (rev : Bool) := if rev then tail else head
def item (rev : Bool) := readOnly [list.ref] 1 (read (side rev) (fun v => yes [v]) no)
def cursorItem := readOnly [(cursor list current).ref] 1 (read current (fun v => yes [v]) no)
def slot (rev : Bool) := if rev then backward else forward
def step (rev : Bool) : Contract :=
  let node := slot rev
  let next := advance rev (near node rev)
  let absent := refuse args
  ⟨args,.branch (.cmp .eq left 0) absent
    (.branch (.fits links (address node rev) 1) (read node (fun v => success (fill [list.ref,next,v])) absent) absent)⟩
end Code
end Linked

end Vive.Core.Reference.Library.Collection
