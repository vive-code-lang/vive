-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Collection.Methods.Linked

/-! A public mutable traversal follows the filled visitor into
    each successive call. Any finite prefix may stop and return
    its edited list. A complete traversal implements a pointwise map. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core Reference.Library.Collection

namespace Linked
open Reference.Library.Collection.Linked
variable {lib : Inventory files}
private def nextName (b : Bool) := if b then "list_iter_mut_next_back" else "list_iter_mut_next"
structure Mutating (lib : Inventory files) (ty : Ty) where
  create : Worker lib "list_iter_mut" [ty] (.ofCounted Methods.Linked.Mutable.create)
  next : (b : Bool) → Worker lib (nextName b) [ty] (.ofCounted (Methods.Linked.Mutable.take b))
  put : Worker lib "list_iter_mut_put" [ty] (.ofCounted Methods.Linked.Mutable.put)
  size : Worker lib "list_iter_mut_len" [ty] (.ofCounted Methods.Linked.Mutable.size)
  close : Worker lib "list_iter_mut_close" [ty] (.ofCounted Methods.Linked.Mutable.finish)

def mutating (lib : Inventory files) (ty : Ty) : Result (Mutating lib ty) := do
  let create ← Worker.read lib _ [ty] _
  let next ← Worker.both (fun b => Worker.read lib (nextName b) [ty] (.ofCounted (Methods.Linked.Mutable.take b)))
  return ⟨create,next,← Worker.read lib _ [ty] _,← Worker.read lib _ [ty] _,← Worker.read lib _ [ty] _⟩

namespace Mutating
variable (w : Mutating lib ty)
def calls (x : Full) (f : Replacement) (directions : List Bool) :=
  let start := Mutable.begin x
  let out := Mutable.finish x f directions
  w.create.runs (Visit.create x) ∧
  Mutable.path (fun b => (w.next b).runs) w.put.runs f start directions ∧
  w.size.runs (Visit.left out.toWindow) ∧ w.close.runs (Visit.close out.toWindow)
theorem history (x : Full) (f : Replacement) (ds : List Bool) : w.calls x f ds := by
  refine ⟨w.create.executes _,?_,w.size.executes _,w.close.executes _⟩
  exact Mutable.traverse (fun b => (w.next b).executes) w.put.executes _ f ds
theorem prefixResult (x : Full) (f : Replacement) (ds : List Bool) :
    let out := Mutable.finish x f ds
    w.calls x f ds ∧ out.arena.Represents (modifiedItems f (taken x.items ds) x.items) ∧
      out.items=pending x.items ds ∧ out.items.length=x.items.length-ds.length ∧ out.mem=x.mem := by
  let start := Mutable.begin x
  have all := (start.walk f ds).represented
  rw [Mutable.changes] at all
  have future : (Mutable.finish x f ds).items=pending x.items ds := Mutable.future start f ds
  exact ⟨w.history x f ds,all,future,by rw [future,fewer],(Mutable.source start f ds).1⟩
theorem map (x : Full) (f : Replacement) (ds : List Bool) (enough : x.items.length ≤ ds.length) :
    w.calls x f ds ∧ (Mutable.finish x f ds).arena.Represents (x.items.map (replaceOne f)) :=
  ⟨w.history x f ds,Mutable.complete x f ds enough⟩
theorem identity (x : Full) (ds : List Bool) :
    w.calls x Node.item ds ∧ (Mutable.finish x Node.item ds).toState=x.toState :=
  ⟨w.history x Node.item ds,Mutable.identity (Mutable.begin x) ds⟩
end Mutating
end Linked

end ViveProofs.Libraries.Authored
