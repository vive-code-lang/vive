-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Frame

/-! A checked unlink reads both neighboring handles, connects them
    and stores the prior free-chain head in the released link.
    The item transfer then closes the directory update. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
open Stages
namespace Code
def neighbors (n : Scalar) := Stages.step (neighbor n true) fun l =>
  Stages.step (neighbor n false) fun k => ready (l,k)
def unlink (n : Scalar) := Stages.step (neighbors n) fun (l,k) =>
  Stages.step (connect old l k) fun table =>
    Stages.step (write table n false free) fun ptr => ready (ptr,k)
def retire (n : Scalar) := Stages.step (unlink n) fun (table,k) =>
  Stages.step (vacate table n) fun (out,item) => ready ({out with free:=n},k,item)
end Code
def Arena.detach (a : Arena) (p n q : Link) := (a.connect p q).write n false a.vacant
namespace Frame
variable {x : Context} {h : Link} {n : Scalar}
theorem neighbors (pos : evaluate x.input n=h) (v : valid h)
    (l : x.arena.near h true=some p) (r : x.arena.near h false=some q) :
    Continues x.input (Code.neighbors n) (fun ptr => evaluate x.input ptr.1=p ∧ evaluate x.input ptr.2=q) :=
  (read pos v l).then_ (fun _ a => (read pos v r).then_ (fun _ b => supplied ⟨a,b⟩))
theorem detach (pos : evaluate x.input n=h) (fit : x.arena.Fits h)
    (left : x.arena.near h true=some p) (right : x.arena.near h false=some q)
    (prev : x.arena.endPoint p) (next : x.arena.endPoint q) :
    Continues x.input (Code.unlink n) (fun res => Frame x res.1 (x.arena.detach p h q) ∧ evaluate x.input res.2=q) := by
  apply (neighbors pos fit.valid left right).then_
  rintro ⟨l,r⟩ ⟨a,b⟩
  apply (connect (original x) a b prev next).then_
  intro table binds
  have valid := fit.same (Arena.link_size _ p q)
  exact (write binds pos (original x).free valid false).then_ (fun _ aligned => supplied ⟨aligned,b⟩)
theorem retire {node : Node} (pos : evaluate x.input n=node.id) (site : x.arena.At p node q)
    (prev : x.arena.endPoint p) (next : x.arena.endPoint q) :
    Continues x.input (Code.retire n) (fun res =>
      Frame x res.1 (x.arena.release node) ∧ evaluate x.input res.2.1=q ∧ value x.input res.2.2=node.item) := by
  apply (detach pos site.fits site.before site.after prev next).then_
  rintro ⟨table,k⟩ ⟨binds,key⟩
  have active : Resident (x.arena.detach p node.id q) node := by
    simpa [Resident,Arena.detach,Arena.write,Arena.cell] using site.item
  apply (vacate binds pos active).then_
  rintro ⟨out,payload⟩ ⟨updated,item⟩
  have dest : evaluate x.input out.top=x.arena.top := by
    have value := updated.top
    simpa [Arena.erase,Arena.set,Arena.detach,Arena.write] using value
  apply supplied
  rw [Arena.expose site]
  exact ⟨directory updated dest pos,key,item⟩
end Frame
end Linked

end Vive.Core.Reference.Library.Collection
