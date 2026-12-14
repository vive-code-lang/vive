-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Compacting.Plan

/-! Entry, mutable iterator and run handles all transfer
    an owned resident through a single sparse slot. The
    structural role retains any logical endpoints. -/
namespace Vive.Core.Reference.Library.Collection

namespace Ring

inductive Kind where | entry | iter | pair deriving DecidableEq
inductive Query where | index | iter (back : Bool) | run (second : Bool) deriving DecidableEq
def Query.kind : Query→Kind | .index=>.entry | .iter _=>.iter | .run _=>.pair
def Query.indexed (q : Query) := q.kind != .iter
def role (record : List α→α) (k : Kind) (v a b : α) := if k=.entry then v else record [v,a,b]
def args (q : Query) (src held item : Option α) (index : α) :=
  [src]++(if q.indexed then [some index] else [])++[held,item]
namespace Plan
def src : Source := ⟨.sparse,"slots"⟩
def head := arg "head"
def low := arg "low"
def high := arg "high"
def ix := arg "index"
def row := store src
def cap := capacity src
def len := length src
def ring_ (v : Term) := tuple [v,bits head]
def ring := ring_ row
def wrap (k : Kind) (v : Term) (l h : Scalar := low) := role tuple k v (bits l) (bits h)
def queue (n : Term) (a b : Scalar) := tuple [n,bits a,bits b]
def start (range_ : Bool) : Contract :=
  let before := [some ring,some (bits low),some (bits high),none]
  let ok := success [none,bits low,bits high,queue ring low high]
  let no := refuse before
  if range_ then ⟨before,.branch (.cmp .le low high) (.branch (.cmp .le high len) ok no) no⟩
  else ⟨[ring,none],success [none,queue ring 0 len]⟩
def capacity_ := cap-head
def split (before : Fields) (after_ : Scalar → Fields) : Contract :=
  ⟨before,.branch (.cmp .lt len capacity_) (success (after_ len)) (success (after_ capacity_))⟩
def runs := split [ring,none] fun a => [none,queue ring a (len-a)]
def piece (i n : Scalar) := tuple [bits i,bits n]
def shared := split [ring.ref,none,none] fun a => [ring.ref,piece head a,piece 0 (len-a)]
def bucket (pos : Scalar) (found : Scalar → Tree Outcome) : Tree Outcome :=
  let i := head+pos
  .branch (.cmp .le cap i) (found (i-cap)) (found i)
def lookup : Contract :=
  let fields := [some ring.ref,some (bits ix),none]
  let bad := refuse fields
  let at_ i := Adapter.Diagram.branch (Question.has src i) (success [ring.ref,bits ix,Sequence.loan src i]) bad
  ⟨fields,.branch (.cmp .lt ix len) (bucket ix at_) bad⟩
def size (pair : Bool) := readOnly [(queue ring low high).ref] (if pair then 2 else 1)
  (yes (if pair then [bits low,bits high] else [bits (high-low)]))
def close : Contract := ⟨[queue ring low high,none],success [none,ring]⟩
def range (q : Query) := args q (wrap q.kind ring low high) none none (bits ix)
def index_ : Query→Scalar | .iter true=>high-1 | .iter false=>low | .run true=>low+ix | _=>ix
def from_ : Query→Scalar | .iter false=>low+1 | _=>low
def until_ : Query→Scalar | .iter true=>high-1 | _=>high
def remove (at_ : Scalar) := Compacting.Plan.edit .vacate row at_
def entry (r : Term) (i : Scalar) := tuple [r,bits i]
def hold (q : Query) (p : Scalar) := wrap q.kind (entry (ring_ (remove p).revised) p) (from_ q) (until_ q)
def hit (q : Query) (i : Scalar) := success (args q none (hold q i) (remove i).removed (bits ix))
def check (q : Query) (good no : Tree Outcome) := match q with
  | .index=>good | .iter _=>.branch (.cmp .lt low high) good no
  | .run b=>.branch (.cmp .lt ix (if b then high else low)) good no
def find (q : Query) : Contract :=
  let no := refuse (range q)
  let pos := index_ q
  let found := fun i=>Adapter.Diagram.branch (Question.edit (remove i)) (hit q i) no
  ⟨range q,check q (.branch (.cmp .lt pos len) (bucket pos found) no) no⟩
def item := object "item"
def edit := Compacting.Plan.edit .occupy row ix item
def put (k : Kind) : Contract :=
  let args := [some (wrap k (entry ring ix) low high),some item,none]
  ⟨args,.branch (.edit edit) (success [none,none,wrap k (ring_ edit.revised) low high]) (refuse args)⟩
end Plan
end Ring

end Vive.Core.Reference.Library.Collection
