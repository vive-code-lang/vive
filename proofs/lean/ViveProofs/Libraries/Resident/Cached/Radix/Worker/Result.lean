-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Radix.Worker.Code

namespace ViveProofs.Libraries.Resident.Cached.Radix

open Vive.Core Reference Library IndexedSort

namespace Worker

open Stable (Indices Plan IndexMap)
open KeySort (Rows)

def Accepts (v : Rows) (orig : Indices) (m : Memory) (P : Post) :=
  ∀ t, orig.Same t → Stable.Run v.positions t.map 0 v.n → P true (args v t) m

abbrev Order_ (v : Rows) := Ranked (part (words v) 64) v.n

def copying (v : Rows) (t : Indices) (i : Nat) (s : Bank) :=
  ((base v t s).set 12 (reg v.n)).set 9 (reg i)

variable {p : Checked} {pol : RunPolicy} {m : Memory} {P : Post} {v : Rows} {orig : Indices}
  (g : Layout p q) (key : IsWord v) (width : supported v.n) (final_ : Accepts v orig m P)

include g key width final_

omit width in
private theorem done (order : Order_ v src) (same : orig.Same t) (rows : Holds t 0 v.n src) (s : Bank) :
    PC p pol q 80 m (base v t s) P := by
  have ranked : Order_ v t.map := order.reindex fun i lt => by simpa [chunk] using rows i lt
  exact At.finish (g.body.site 80) (args v t) rfl (final_ t same (key.sorted (complete ranked)))

private theorem copy (i : Nat) (le : i ≤ v.n) (t : Indices) (hold : Arena v.n v.n 0 orig t src)
    (order : Order_ v src) (placed : Holds t 0 i src) (s : Bank) : PC p pol q 74 m (copying v t i s) P := by
  refine At.lt (g.body.site 74) (Nat.lt_of_le_of_lt le v.limit) v.limit rfl rfl ?_ ?_
  · intro lt
    let pos := v.n+i
    have low := hold.left lt
    have room : i < t.size := by simpa using hold.right lt
    let next_ := t.write i (src i)
    have same : Arena v.n v.n 0 orig next_ src := by
      simpa using hold.output (val:=src i) lt
    have put : Holds next_ 0 (i+1) src := by
      simpa using placed.more (hold.right lt) (Nat.lt_trans (order.bound _ lt) v.limit)
    refine At.compute (g.body.site 75) 20 (add v.n i) rfl ?_
    refine load (g.body.site 76) t rfl rfl low (hold.fit width low) (hold.source _ lt) ?_
    refine Indices.store (g.body.site 77) t (j:=src i) rfl rfl rfl room (hold.fit width room) ?_
    refine At.compute (g.body.site 78) 9 (inc i) rfl (At.jump (g.body.site 79) ?_)
    exact At.rebase (copy (i+1) lt next_ same order put) rfl
  · intro no
    have eq : i = v.n := by omega
    exact At.rebase (done g key final_ order hold.same (eq ▸ placed)) rfl
termination_by v.n-i
decreasing_by change v.n - (i+1) < v.n - i; omega

theorem deliver (t : Indices) (hold : Arena v.n a b orig t src) (order : Order_ v src)
    (s : Bank) : PC p pol q 72 m (state v a b 64 t s) P := by
  have cases_ := hold.sides
  have lim := v.limit
  unfold Sides at cases_
  refine testEq (g.body.site 72) rfl rfl (show a < UInt64.size by omega) (show 0 < UInt64.size by decide) ?_ ?_
  · intro eq
    subst a
    exact At.rebase (done g key final_ order hold.same hold.source) rfl
  · intro no
    rcases cases_ with ⟨hit,_⟩ | ⟨rfl,rfl⟩
    · exact (no hit).elim
    refine At.write (g.body.site 73) 9 0 rfl ?_
    exact At.rebase (copy g key width final_ 0 (Nat.zero_le _) t hold order Holds.empty) rfl

end Worker

end ViveProofs.Libraries.Resident.Cached.Radix
