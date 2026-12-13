-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Merge.Code

namespace ViveProofs.Libraries.Resident.Stable.IndexMerge

open Vive.Core Reference Library IndexedSort

variable {p : Checked} {q : CheckedProc} {policy : Bool} {w : Reader policy} {src dst : Indices}
  {lo mid hi i j k : Nat} {pol : RunPolicy} {m : Memory}
  {c : Target p} (g : Body q (code policy c.name) 6) (h : Valid w src lo mid hi) (fits : hi ≤ dst.size)
  (here : Gathering w src dst lo mid hi i j k) (more : More w src p pol q m lo mid hi (k+1))

include g h fits here more

theorem left (active : i < mid) (pick : j < hi → (ordering w).le (src.map i) (src.map j)) (r : UInt64) (s : Bank) :
    PC w p pol q (w.offset 11) m ((state w src dst lo mid hi i j k r s).set (w.offset 10) (reg (src.map i))) (result w src dst lo mid hi m) := by
  have inside := here.room (.inl active)
  have low := Nat.lt_of_lt_of_le inside fits
  have fit := Nat.lt_trans inside h.sized
  let out := dst.write k (src.map i)
  have size : hi ≤ out.size := by simpa [out] using fits
  have next : Gathering w src out lo mid hi (i+1) j (k+1) :=
    Progress.left h.pair here active pick (dst.at_write low (src.sized i)) (fun _ p => dst.kept (by omega))
  cases policy <;> (
    refine Indices.store (g.site (w.offset 11)) dst (j := src.map i) rfl rfl rfl low fit ?_
    refine At.bin (g.site (w.offset 12)) (inc k) rfl ?_
    refine At.bin (g.site (w.offset 13)) (inc i) rfl (At.jump (g.site (w.offset 14)) ?_)
    have changed : Indices.Changed lo hi dst out := .write ⟨here.output.1,inside⟩
    exact prior (At.rebase (more (i+1) j out size next r) rfl) changed)

theorem right (active : j < hi) (pick : i < mid → (ordering w).le (src.map j) (src.map i)) (r : UInt64) (s : Bank) :
    PC w p pol q (w.offset 17) m ((state w src dst lo mid hi i j k r s).set (w.offset 11) (reg (src.map j))) (result w src dst lo mid hi m) := by
  have inside := here.room (.inr active)
  have low := Nat.lt_of_lt_of_le inside fits
  have fit := Nat.lt_trans inside h.sized
  let out := dst.write k (src.map j)
  have size : hi ≤ out.size := by simpa [out] using fits
  have next : Gathering w src out lo mid hi i (j+1) (k+1) :=
    Progress.right h.pair here active pick (dst.at_write low (src.sized j)) (fun _ p => dst.kept (by omega))
  cases policy <;> (
    refine Indices.store (g.site (w.offset 17)) dst (j := src.map j) rfl rfl rfl low fit ?_
    refine At.bin (g.site (w.offset 18)) (inc k) rfl ?_
    refine At.bin (g.site (w.offset 19)) (inc j) rfl (At.jump (g.site (w.offset 20)) ?_)
    have changed : Indices.Changed lo hi dst out := .write ⟨here.output.1,inside⟩
    exact prior (At.rebase (more i (j+1) out size next r) rfl) changed)

def loaded (w : Reader b) (src dst : Indices) (lo mid hi i j k : Nat) (r : UInt64) (s : Bank) :=
  let both := (state w src dst lo mid hi i j k r s).set (w.offset 10) (reg (src.map i))
  both.set (w.offset 11) (reg (src.map j))

private theorem choose (a : i < mid) (b : j < hi)
    (rank : Rank w.order (w.values (src.map i)) (w.values (src.map j)) r) (s : Bank) :
    PC w p pol q (w.offset 9) m (loaded w src dst lo mid hi i j k r s) (result w src dst lo mid hi m) := by
  cases policy <;> (
    refine At.branch (g.site (w.offset 9)) (r ≠ 2) ?_ ?_ ?_
    · rcases rank.values with e | e | e <;> rw [e] <;> rfl
    · intro le
      have cmp := h.pair.tie_left ⟨here.i_low,a⟩ ⟨here.j_low,b⟩ (rank.left.mp le)
      exact At.rebase (left g h fits here more a (fun _ => cmp) r) rfl
    · intro no
      have eq : r = 2 := Classical.byContradiction no
      have cmp : (ordering w).le (src.map j) (src.map i) :=
        ⟨rank.right.mp (by rw [eq]; decide),fun h => ((rank.left.mpr h) eq).elim⟩
      exact At.rebase (right g h fits here more b (fun _ => cmp) r) rfl)

theorem both (cmp : Compares w p c.proc pol m)
    (a : i < mid) (b : j < hi) (prev : UInt64) (s : Bank) :
    PC w p pol q 6 m (state w src dst lo mid hi i j k prev s) (result w src dst lo mid hi m) := by
  have below := Nat.lt_of_lt_of_le a h.pair.hi
  have u := (h.pair.from_ ⟨here.i_low,below⟩).2
  have v := (h.pair.right.from_ _ ⟨here.j_low,b⟩).2
  obtain ⟨_,r,ran,post⟩ := cmp _ _ (Nat.lt_of_lt_of_le u h.below) (Nat.lt_of_lt_of_le v h.below) prev
  cases policy <;> (
    refine Indices.load (g.site 6) src rfl rfl (Nat.lt_of_lt_of_le below h.input) (Nat.lt_trans below h.sized) ?_
    refine Indices.load (g.site 7) src rfl rfl (Nat.lt_of_lt_of_le b h.input) (Nat.lt_trans b h.sized) ?_)
  case' true => refine At.drop (g.site 8) prev rfl ?_
  all_goals
    refine At.call c (g.site (w.offset 8)) (·.set (w.offset 9) (r.map Value.word)) ran rfl
      (restore_set rfl (by simp [Reader.offset,withPolicy])) ?_
    cases r with
    | some x => exact At.rebase (choose g h fits here more a b post) rfl
    | none =>
      exact At.finish (g.site (w.offset 22)) (args w src dst lo mid hi) rfl ⟨dst,rfl,rfl,.refl,by simp,fun _ => post⟩

variable (cmp : Compares w p c.proc pol m)

omit fits here more in
include cmp in
private theorem loop (k : Nat) : More w src p pol q m lo mid hi k := by
  intro i j dst fits here r s
  have mid_ := Nat.lt_of_le_of_lt h.pair.hi h.sized
  have right_ := Nat.lt_of_le_of_lt here.j_high h.sized
  have step (_ : k < hi) : More w src p pol q m lo mid hi (k+1) := loop (k+1)
  cases policy <;> (
    refine At.lt (g.site 4) (Nat.lt_of_le_of_lt here.i_high mid_) mid_ rfl rfl ?_ ?_
    · intro a
      have next := step (here.room (.inl a))
      refine At.lt (g.site 5) right_ h.sized rfl rfl ?_ ?_
      · intro b
        exact both g h fits here next cmp a b r s
      · intro no
        have low := Nat.lt_of_lt_of_le a h.pair.hi
        refine Indices.load (g.site (w.offset 10)) src rfl rfl (Nat.lt_of_lt_of_le low h.input) (Nat.lt_trans low h.sized) ?_
        exact left g h fits here next a (by intro b; omega) r s
    · intro no
      refine At.lt (g.site (w.offset 15)) right_ h.sized rfl rfl ?_ ?_
      · intro b
        have next := step (here.room (.inr b))
        refine Indices.load (g.site (w.offset 16)) src rfl rfl (Nat.lt_of_lt_of_le b h.input) (Nat.lt_trans b h.sized) ?_
        exact right g h fits here next b (by intro a; omega) r s
      · intro done
        have full := here.done ⟨by omega,by omega⟩
        exact At.finish (g.site (w.offset 21)) (args w src dst lo mid hi) rfl ⟨dst,rfl,rfl,.refl,fun _ => full,by simp⟩)
termination_by hi-k

omit here more in
include cmp in
/-- A merge only writes the index buffer. On success the combined
    run orders by key and original position. A comparator refusal
    can leave a partially written index range. -/
theorem worker : ∃ fuel ok ys, Returns p pol fuel (Machine.frame q (args w src dst lo mid hi)) m ok
    (args w src ys lo mid hi) m ∧ Response w dst ys lo hi ok := by
  have out : Produces p pol (Machine.frame q (args w src dst lo mid hi)) m (result w src dst lo mid hi m) := by
    cases policy <;> (
      refine Produces.start g (n := w.offset 12) (s := base w src dst lo mid hi Bank.empty) ?_ rfl
      refine At.set (g.site 0) lo.toUInt64 rfl ?_
      refine At.set (g.site 1) mid.toUInt64 rfl ?_
      refine At.set (g.site 2) lo.toUInt64 rfl ?_
      refine At.set (g.site 3) 1 rfl ?_
      exact At.rebase (loop g h cmp lo lo mid dst fits (Progress.initial h.pair) 1) rfl)
  obtain ⟨n,ok,_,_,ran,ys,rfl,rfl,post⟩ := out
  exact ⟨n,ok,ys,ran,post⟩

end ViveProofs.Libraries.Resident.Stable.IndexMerge
