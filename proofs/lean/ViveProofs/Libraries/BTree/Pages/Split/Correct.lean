-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Split.Worker
import ViveProofs.Libraries.BTree.Pages.Split.Rebuild
import ViveProofs.Libraries.BTree.Pages.Expansion
import ViveProofs.Libraries.BTree.Pages.Mass

namespace ViveProofs.Libraries.BTree.Pages.Split

open Vive.Core Reference IndexedSort
open Resident.Stable (Indices)
variable {w u : Indices} {x : Site} {c : Window} {l r : Row} {s : Supply}

def answer (x : Site) (c : Window) (h : Nat) (l : Row) (k : Nat) (r : Row)
    (w : Indices) (outside : List Nat) (s : Supply) (m : Memory) : Post :=
  fun b ys after => ∃ u, b=true ∧ ys=args x u (s.next w) ∧ after=m ∧ Neighbors u x c h l k r ∧
    Expansion w u outside (Merge.tree x c l k r).pages (x.tree c l k r).pages (s.next w)

/-- Split any full child of a non-full page using the tree's
    reserved capacity. The separator rises between two four-key
    children. Merge.order gives the unchanged sparse traversal. -/
theorem split (g : Layout p q) (f : Full w x c h l k r) (pick : x.right=s.pick)
    (pool : Pool w (outside++(Merge.tree x c l k r).pages) s)
    (reserved : 20*(cap/4+3) ≤ w.size) (ok : Allowance w outside (Merge.tree x c l k r) cap) :
    Produces p pol (Machine.frame q (args x w s)) m (answer x c h l k r w outside s m) := by
  have fits := Nat.le_trans (ok.room f.parent) reserved
  have alloc := pool.allocate fits
  rw [←pick] at alloc
  have perm := Merge.pages (x:=x) (c:=c) (l:=l) (k:=k) (r:=r)
  have nd := (Expansion.addPage alloc perm .refl).unique
  have h := f.room pool.width alloc.address nd
  refine (worker g h pool pick fits).weaken ?_
  rintro _ _ _ ⟨u,rfl,rfl,rfl,done⟩
  have pair := rebuild f h nd done
  have edit := (footprint h done).enlarge fun _ hit => (x.pageOrder c l k r).mem_iff.mpr (List.mem_append_left _ hit)
  exact ⟨u,rfl,rfl,rfl,pair,Expansion.addPage alloc perm edit⟩

end ViveProofs.Libraries.BTree.Pages.Split
