-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Pool

namespace ViveProofs.Libraries.BTree.Pages

open Resident.Stable (Indices)

/-- A split can add pages to this subtree without touching another
    active subtree or the remaining free stack. -/
structure Expansion (w u : Indices) (outside old now : List Nat) (s : Supply) : Prop where
  retain : ∀ a, a ∈ old → a ∈ now
  edit : Changed w u now
  pool : Pool u (outside++now) s

namespace Expansion

variable {w v u : Indices} {outside xs ys zs : List Nat}

theorem unique (g : Expansion w u outside xs ys s) : ys.Nodup :=
  (List.pairwise_append.mp g.pool.distinct).2.1

theorem refl (p : Pool w (outside++xs) s) : Expansion w w outside xs xs s :=
  ⟨fun _ hit => hit,.refl,p⟩

theorem trans (x : Expansion w v outside xs ys s) (y : Expansion v u outside ys zs t) :
    Expansion w u outside xs zs t :=
  ⟨fun a mem => y.retain a (x.retain a mem),(x.edit.enlarge y.retain).trans y.edit,y.pool⟩

theorem addPage (p : Pool w (a::(outside++xs)) s) (perm : ys.Perm (a::xs)) (edit : Changed w u ys) :
    Expansion w u outside xs ys s := by
  have sorted := p.reorder (List.perm_middle.symm.trans (List.Perm.append_left outside perm.symm))
  exact ⟨fun _ hit => perm.mem_iff.mpr (List.mem_cons_of_mem _ hit),edit,
    sorted.moved (edit.enlarge (fun _ hit => List.mem_append_right _ hit))⟩

end Expansion
end ViveProofs.Libraries.BTree.Pages
