-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Radix.Worker.Passes

namespace ViveProofs.Libraries.Resident.Cached.Radix

open Vive.Core Reference Library IndexedSort

namespace Worker

open Stable (Indices Plan IndexMap)
open KeySort (Rows)

def begin_ (v : Rows) (t : Indices) (s : Bank) := (base v t s).put 7 (words v 0)
def seed (v : Rows) (t : Indices) (i : Nat) (s : Bank) :=
  ((begin_ v t s).set 9 (reg i)).put 10 (variation (words v) i)

variable {p : Checked} {pol : RunPolicy} {m : Memory} {P : Post} {v : Rows} {orig : Indices}
  (g : Layout p q) (key : IsWord v) (width : supported v.n) (final_ : Accepts v orig m P)

include g key width final_

private theorem seeded (t : Indices) (same : orig.Same t) (bound : t.size = space v.n)
    (fixed : Holds t 0 v.n id) (s : Bank) : PC p pol q 19 m (seed v t v.n s) P := by
  have arena : Arena v.n 0 v.n orig t id := ⟨same,bound,.inl ⟨rfl,rfl⟩,fixed⟩
  refine At.write (g.body.site 19) 12 0 rfl ?_
  refine At.write (g.body.site 20) 13 v.n.toUInt64 rfl ?_
  refine At.write (g.body.site 21) 14 0 rfl ?_
  exact At.rebase (passes g key width final_ 0 (by decide) _ _ _ _ arena (initial (words v) v.n)) rfl

private theorem fill (i : Nat) (le : i ≤ v.n) (t : Indices) (same : orig.Same t) (bound : t.size = space v.n)
    (fixed : Holds t 0 i id) (s : Bank) : PC p pol q 11 m (seed v t i s) P := by
  have fit := Nat.lt_of_le_of_lt le v.limit
  refine At.lt (g.body.site 11) fit v.limit rfl rfl ?_ ?_
  · intro lt
    let val := words v i
    let next_ := t.write i i
    have room : i < t.size := by rw [bound]; unfold space; omega
    have placed : Holds next_ 0 (i+1) id := by
      simpa using fixed.more (show 0+i < t.size by omega) fit
    refine Indices.store (g.body.site 12) t (j:=i) rfl rfl rfl room fit ?_
    refine g.keyAt.call key (g.body.site 13) (init:=s 2) lt rfl rfl ?_
    refine At.write (g.body.site 14) 11 (val ^^^ words v 0) rfl ?_
    refine At.drop (g.body.site 15) val rfl rfl ?_
    refine At.write (g.body.site 16) 10 (variation (words v) (i+1)) rfl ?_
    refine At.compute (g.body.site 17) 9 (inc i) rfl (At.jump (g.body.site 18) ?_)
    exact At.rebase (fill (i+1) lt next_ (same.trans ⟨rfl,Indices.size_write⟩) (Indices.size_write.trans bound) placed) rfl
  · intro no
    have eq : i = v.n := by omega
    subst i
    exact seeded g key width final_ t same bound fixed s
termination_by v.n-i
decreasing_by change v.n - (i+1) < v.n - i; omega

theorem setup (bound : orig.size = space v.n) (s : Bank) : PC p pol q 9 m (begin_ v orig s) P := by
  refine At.write (g.body.site 9) 9 0 rfl ?_
  refine At.write (g.body.site 10) 10 0 rfl ?_
  exact At.rebase (fill g key width final_ 0 (Nat.zero_le _) orig (.refl _) bound Holds.empty) rfl

end Worker

end ViveProofs.Libraries.Resident.Cached.Radix
