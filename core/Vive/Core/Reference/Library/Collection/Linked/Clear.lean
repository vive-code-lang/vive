-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Survivors

/-! Clearing unlinks every item from front to back and invokes its
    implicit disposal in that same logical order. The arena
    retains its backing capacity for subsequent insertion. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Clear
def list (a : Arena) (xs : List Node) := xs.foldl Arena.release a
def memory (m : Memory) (xs : List Node) := xs.foldl (fun u n => Reference.release n.item u) m
theorem managed {a : Arena} (h : a.Managed xs ks) : (list a xs).Managed [] (freeList xs ks) := by
  induction xs generalizing a ks with
  | nil => exact h
  | cons n ns ih =>
    have rest := ih (Arena.freeing (l:=[]) h)
    simpa [list,freeList,ids] using rest
def clear (x : Owned) : Owned :=
  let a := list x.arena x.items
  let m := memory x.mem x.items
  ⟨⟨a,x.policy,m⟩,[],freeList x.items x.free,managed x.managed⟩
theorem stable (a : Arena) (xs : List Node) :
    (list a xs).cap=a.cap ∧ (list a xs).top=a.top ∧ (list a xs).links.size=a.links.size := by
  induction xs generalizing a with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons n ns ih => simpa [list] using ih (a.release n)
def one (a : Arena) := #[some a.pack]
def spec (x : Full) : Adapter.Call :=
  ⟨one x.arena,x.mem,x.policy,x.items.length,true,one (list x.arena x.items),memory x.mem x.items⟩
end Clear
end Linked

end Vive.Core.Reference.Library.Collection
