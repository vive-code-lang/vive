-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Compacting.Service
import Vive.Core.Reference.Library.Collection.Sequence

/-! Decision trees for ownership transfers in a bounded compaction.
    A visit lends its vacancy to a pending role. Refilling puts a
    resident in the kept prefix, while omission leaves the vacancy. -/
namespace Vive.Core.Reference.Library.Collection

namespace Compacting

namespace Plan
open Mutation (Edit)
def vector : Source := ⟨.buffer,"vec"⟩
def scan : Source := ⟨.compact,"scan"⟩
def buf := store vector
def cur := store scan
def lo := arg "first"
def hi := arg "stop"
def left := arg "left"
def count := length vector
def seed := object "seed"
def item := object "item"
def role (c : Term) (n : Scalar) := tuple [c,bits n]
def tagged (clone : Bool) (t : Term) := if clone then tuple [t,seed] else t
def token := role cur left
def edit (kind : Edit) (table : Term) (index : Scalar := 0) (value : Term := bits 0) : Mutation.Request :=
  ⟨kind,capture table,index,capture value⟩
def first := edit .next cur
def after := role first.revised (left-1)
def old := first.removed
def later (value : Term) := edit .refill first.revised 0 value
def next (value : Term) := role (later value).revised (left-1)
def set := edit .refill cur 0 item
def start (a : Scalar) := edit .openCursor buf a
def started (a n : Scalar) := role (start a).removed (n-a)

def fields (whole clone : Bool) (v seed t : Option Term) :=
  [v]++(if whole then [] else fill [bits lo,bits hi])++(if clone then [seed] else [])++[t]
def setup (whole : Bool) (a n : Scalar) (ok bad : Tree Outcome) :=
  let hit := Adapter.Diagram.branch (Question.edit (start a)) ok bad
  Adapter.Diagram.branch (Question.cmp .le a n) (if whole then hit else .branch (.cmp .le n count) hit bad) bad
def begin_ (whole clone : Bool) : Contract :=
  let a := if whole then 0 else lo
  let n := if whole then count else hi
  let args := fields whole clone buf seed none
  let result := fields whole clone none none (tagged clone (started a n))
  ⟨args,setup whole a n (success result) (refuse args)⟩
def remaining := Sequence.count [token.ref] left
def peekSeed := readOnly [(tagged true token).ref] 1 (yes [seed.ref])
def whenNext (ok bad : Tree Outcome) :=
  Adapter.Diagram.branch (Question.cmp .eq left 0) bad (.branch (.edit first) ok bad)
def visit (clone : Bool) : Contract :=
  let args := [some (tagged clone token),none,none]
  let ok := success [none,tagged clone after,old]
  let bad := refuse args
  let result := whenNext ok bad
  ⟨args,if clone then .branch (.cmp .le left 1) bad result else result⟩
def put (clone retry : Bool) : Contract :=
  let args := [some (tagged clone token),some item,none]
  let out := tagged clone (role set.revised left)
  ⟨args,.branch (.edit set) (success [none,none,out]) (if retry then Reachable.impossible else refuse args)⟩
def skip : Contract := ⟨[token,none],success [none,token]⟩
def take : Contract :=
  let args := [some token,none]
  ⟨args,whenNext (success [after,old]) (refuse args)⟩
def reuse (t : Term) (ok bad : Tree Outcome) :=
  whenNext (.branch (.edit (later t)) ok Reachable.impossible) bad
def retain : Contract :=
  let args := [some token]
  ⟨args,reuse old (success [next old]) (refuse args)⟩
def replace : Contract :=
  let args := [some token,some item]
  ⟨args,reuse item (success [next item,old]) (refuse args)⟩
def close (clone : Bool) : Contract :=
  if clone then ⟨[tagged true token,none,none],success [none,ready cur,seed]⟩
  else ⟨[token,none],success [none,ready cur]⟩
def last : Contract :=
  let args := [some (tagged true token),none,none]
  let bad := refuse args
  let empty := success [none,ready cur,seed]
  let single := reuse seed (success [none,ready (later seed).revised,old]) bad
  ⟨args,.branch (.cmp .le left 1) (.branch (.cmp .eq left 0) empty single) bad⟩
end Plan
end Compacting

end Vive.Core.Reference.Library.Collection
