-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Free
import Vive.Core.Reference.Library.Collection.Linked.Into

/-! The remaining arena’s free list is the reverse sequence of
    handles just transferred, followed by the original free pool. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
def retire (n : Option Node) (spare : Pool) := (n.map Node.id).toList ++ spare
theorem deletion {a : Arena} (f : Focus) (h : a.Managed f.items ks) :
    (f.removed a).Managed f.without.items (retire f.node ks) := by
  cases f with
  | off xs => exact h
  | on l n r => rw [Focus.deleted]; exact Arena.freeing h
theorem Full.freed (x : Full) (b : Bool) (p : x.arena.Managed x.items pool) :
    (x.pop b).arena.Managed (x.pop b).items (retire (pick b x.items) pool) := by
  let f := Focus.enter b x.items
  have h : x.arena.Managed f.items pool := by simpa [f]
  rw [←Focus.endpoint]; exact deletion f h
def freeList (xs : List Node) (ks : Pool) := (ids xs).reverse++ks
theorem survivors (r : Full) (ds : List Bool) (h : r.arena.Managed r.items pool) :
    (Into.left r ds).arena.Managed (Into.left r ds).items (freeList (taken r.items ds) pool) := by
  induction ds generalizing r pool with
  | nil => exact h
  | cons b bs ih =>
    have one := ih (r.pop b) (r.freed b h)
    rw [Into.left]
    cases got : pick b r.items <;> simpa [freeList,taken,visits,retire,got,ids] using one
end Linked

end Vive.Core.Reference.Library.Collection
