-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.CursorProof

/-! A slot transfer publishes an owned item and a suspended
    cursor. A successful put closes the vacancy and returns
    that cursor or an advanced iterator. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Code
def tr (back : Bool) (n : Scalar) := triple (if back then forward else n) (if back then n else backward) (left-1)
def own (v : Term) := tuple (v :: triple forward backward left)
def holder := own list
def owned := own cur
def start := Handle.transfer list (tuple (list :: triple head tail (length rows)))
def out := Handle.transfer holder list
def left_ := Sequence.count [holder.ref] left

def takeSlot (node : Scalar) := Mutation.Request.mk .vacate (.source rows) (node-1) (.bits 0)
def incoming := object "item"
def putSlot := Mutation.Request.mk .occupy (.source rows) (current-1) (capture incoming)
def changed (m : Mutation.Request) := Code.arena m.revised (store links)
def taking (node : Scalar) (convert : Term → Term) (failed : Tree Outcome) :=
  let req := takeSlot node
  let slot := cursor (changed req) node
  Adapter.Diagram.branch (Question.edit req) (success [none,convert slot,req.removed]) failed
def transfer (back : Bool) : Contract :=
  let from_ := [some holder,none,none]
  let bad := refuse from_
  let node := slot back
  let package : Term → Term := fun v => tuple (v :: tr back (near node back))
  ⟨from_,.branch (.cmp .eq left 0) bad (.branch (.fits links (address node back) 1) (taking node package bad) bad)⟩
def scan (boxed : Bool) := if boxed then tuple [cur] else cur
def inspect (boxed : Bool) : Contract :=
  let from_ := [some (scan boxed),none,none]
  let bad := refuse from_
  ⟨from_,.branch (.cmp .eq current 0) bad (taking current id bad)⟩
def offer (src : Term) := [some src,some incoming,none]
def fill_ (src out : Term) : Contract :=
  let args := offer src
  ⟨args,.branch (.edit putSlot) (success [none,none,out]) (refuse args)⟩
def target := changed putSlot
def put := fill_ owned (own target)
def closeVisit := fill_ cur (cursor target current)
def keepVisit : Contract :=
  let record := tuple [cursor target (near current false)]
  ⟨offer cur,.branch (.fits links (address current false) 1) (fill_ cur record).result (refuse (offer cur))⟩
end Code
end Linked

end Vive.Core.Reference.Library.Collection
