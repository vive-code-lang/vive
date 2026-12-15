-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.Collection.Methods.Linked
import Vive.Core.Reference.Library.Collection.Linked.Survivors

/-! Consuming iteration owns exactly the survivors after each call.
    Premature release retains the iterator for recovery. Successful
    exhaustion transfers every owner and reclaims both arrays. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core Reference.Library.Collection

namespace Linked
open Reference.Library.Collection.Linked
variable {lib : Inventory files}
private def nextName (b : Bool) := if b then "list_into_next_back" else "list_into_next"
structure Consuming (lib : Inventory files) (ty : Ty) where
  start : Worker lib "list_into_iter" [ty] (.ofCounted Methods.Linked.Consuming.start)
  next : (b : Bool) → Worker lib (nextName b) [ty] (.ofCounted (Methods.Linked.Consuming.remove (.pop true b)))
  count : Worker lib "list_into_len" [ty] (.ofCounted Methods.Linked.Consuming.count)
  recover : Worker lib "list_into_remaining" [ty] (.ofCounted Methods.Linked.Consuming.recover)
  release : Worker lib "list_into_release_empty" [ty] (.ofCounted Methods.Linked.Consuming.release)
def consuming (lib : Inventory files) (ty : Ty) : Result (Consuming lib ty) := do
  let start ← Worker.read lib _ [ty] _
  let next ← Worker.both (fun b => Worker.read lib (nextName b) [ty] (.ofCounted (Methods.Linked.Consuming.remove (.pop true b))))
  return ⟨start,next,← Worker.read lib _ [ty] _,← Worker.read lib _ [ty] _,← Worker.read lib _ [ty] _⟩

namespace Consuming
variable (w : Consuming lib ty) (r : Full) (bs : List Bool)
def moves := w.start.runs (Into.open_ r) ∧ Into.calls (fun b => (w.next b).runs) r bs ∧ w.count.runs (Into.size (Into.left r bs))
theorem walk : w.moves r bs := by
  exact ⟨w.start.executes r,Into.executes _ (fun b => (w.next b).executes) _ _,w.count.executes _⟩
theorem stop :
    let out := Into.left r bs
    w.moves r bs ∧ w.recover.runs (Into.rest_ out) ∧ out.arena.Represents (pending r.items bs) ∧
      (taken r.items bs ++ out.items).Perm r.items ∧ out.mem=r.mem :=
  ⟨w.walk r bs,w.recover.executes _,Into.retained r bs,by rw [Into.pending_]; exact partition bs _,(Into.memory r bs).1⟩
theorem directory (h : r.arena.Managed r.items free) :
    let out := Into.left r bs
    w.moves r bs ∧ w.recover.runs (Into.rest_ out) ∧
      out.arena.Managed (pending r.items bs) (freeList (taken r.items bs) free) := by
  exact ⟨w.walk r bs,w.recover.executes _,by simpa using survivors r bs h⟩
theorem complete (enough : r.items.length ≤ bs.length) :
    let out := Into.left r bs
    w.moves r bs ∧ (taken r.items bs).Perm r.items ∧
      w.release.runs ⟨#[some (Into.wrapped out)],out.mem,out.policy,0,true,#[none],Into.settle out⟩ := by
  have empty : (Into.left r bs).items=[] := List.length_eq_zero_iff.mp (by rw [Into.pending_,fewer]; omega)
  refine ⟨w.walk r bs,exhausted enough,?_⟩
  have run := w.release.executes (Into.left r bs)
  change w.release.runs (Into.finish (Into.left r bs)) at run
  have good : (Into.left r bs).items.isEmpty := by rw [empty]; rfl
  rw [Into.finish,if_pos good] at run
  exact run
theorem premature (short : bs.length<r.items.length) :
    let out := Into.left r bs
    let slots := #[some (Into.wrapped out)]
    w.moves r bs ∧ w.release.runs (out.toState.call slots false slots) ∧ w.recover.runs (Into.rest_ out) := by
  have empty : (Into.left r bs).items≠[] := by
    intro z
    have n := fewer bs r.items
    rw [←Into.pending_,z] at n; simp at n; omega
  have run := w.release.executes (Into.left r bs)
  change w.release.runs (Into.finish (Into.left r bs)) at run
  have full : ¬(Into.left r bs).items.isEmpty := fun v => empty (List.isEmpty_iff.mp v)
  rw [Into.finish,if_neg full] at run
  exact ⟨w.walk r bs,run,w.recover.executes _⟩
end Consuming
end Linked

end ViveProofs.Libraries.Authored
