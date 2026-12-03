-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Model.Reflect
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Reverse

def code (swap_ : String) : List Instr :=
  [.step (.set 7 (.reg 3)) 1 1,
   .step (.set 8 (.reg 4)) 2 2,
   .step (.set 5 (.reg 3)) 3 3,
   .step (.set 6 (.reg 4)) 4 4,
   .step (.cmp .lt (.reg 5) (.reg 6)) 5 10,
   .step (.bin .sub 6 (.reg 6) (.lit 1)) 6 6,
   .step (.cmp .lt (.reg 5) (.reg 6)) 7 10,
   .step (.call swap_ [] [0, 1, 2, 5, 6] []) 8 11,
   .step (.bin .add 5 (.reg 5) (.lit 1)) 9 9,
   .jump 4,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  swap_ : Target p
  body : Body q (code swap_.name) 4
  exchange : Body swap_.proc Exchange.code 2

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 7
  return ⟨t,(← body? q (code t.name) 4).down,(← body? t.proc Exchange.code 2).down⟩

abbrev args := Window.swapArgs

def base (w : Window) (data : Storage) (first stop : Nat) (s : Bank) :=
  ((w.bank data s).set 3 (reg first)).set 4 (reg stop)

def state (w : Window) (data : Storage) (first stop lo hi : Nat) (s : Bank) :=
  ((base w data first stop s).set 5 (reg lo)).set 6 (reg hi)

def result (w : Window) (data : Storage) (first stop lo hi : Nat) (m : Memory) : Post := fun ok out after =>
  ∃ ys, ok = true ∧ out = args w ys first stop ∧ after = m ∧ w.Valid ys ∧
    Edits lo hi (w.read data) (w.read ys) ∧ w.read ys = w.read data ∘ reflect lo hi

variable {p : Checked} {q : CheckedProc} {w : Window} {pol : RunPolicy} {m : Memory} {first stop : Nat}
  (g : Layout p q)

include g

private theorem finish (valid : w.Valid data) (short : hi ≤ lo+1)
    (pref : Prefix (args w data first stop) (packed 9 s)) :
    At p pol q 9 10 m s (result w data first stop lo hi m) :=
  At.finish (g.body.site 10) _ pref ⟨data,rfl,rfl,rfl,valid,.same,by rw [Reflect.empty short]; rfl⟩

private theorem loop (data : Storage) (valid : w.Valid data) (lo hi : Nat) (le : lo ≤ hi) (top : hi ≤ w.n) (s : Bank) :
    At p pol q 9 4 m (state w data first stop lo hi s) (result w data first stop lo hi m) := by
  have size := w.sized
  have a : lo < UInt64.size := by omega
  have b : hi < UInt64.size := by omega
  refine At.lt (g.body.site 4) a b rfl rfl ?_ ?_
  · intro nonempty
    refine At.compute (g.body.site 5) 6 (word_sub (show 1 ≤ hi by omega)) rfl ?_
    refine At.lt (g.body.site 6) a (show hi-1 < UInt64.size by omega) rfl rfl ?_ ?_
    · intro wide
      obtain ⟨ys,ran,live,order⟩ := Exchange.six (m := m) (pol := pol) g.exchange valid
        (show lo < w.n by omega) (show hi-1 < w.n by omega)
      refine At.call g.swap_ (g.body.site 7) (·.set 0 (w.root ys)) ran rfl (by exact Nat.le_refl 5)
        (restore_set (by simp) rfl) ?_
      refine At.compute (g.body.site 8) 5 (inc lo) rfl (At.jump (g.body.site 9) ?_)
      refine At.weaken (At.rebase (loop ys live (lo+1) (hi-1) (by omega) (by omega)) rfl) ?_
      intro _ _ _ post
      obtain ⟨zs,safe,fields,mem,current,moves,rev⟩ := post
      refine ⟨zs,safe,fields,mem,current,?_,?_⟩
      · rw [order] at moves
        exact .next ⟨Nat.le_refl _,nonempty⟩ ⟨by omega,by omega⟩ (moves.extend (by omega) (by omega))
      · rw [rev,order,Reflect.peel (by omega)]
    · intro done; exact finish g valid (by omega) rfl
  · intro empty; exact finish g valid (by omega) rfl
termination_by hi-lo
decreasing_by omega

theorem worker (valid : w.Valid data) (low : lo ≤ hi) (high : hi ≤ w.n) :
    ∃ fuel ys, Returns p pol fuel (Machine.frame q (args w data lo hi)) m true (args w ys lo hi) m ∧
      w.Valid ys ∧ Edits lo hi (w.read data) (w.read ys) ∧ w.read ys = w.read data ∘ reflect lo hi := by
  have out : Produces p pol (Machine.frame q (args w data lo hi)) m (result w data lo hi lo hi m) := by
    refine Produces.start g.body (s := base w data lo hi Bank.empty) (n := 9) ?_ rfl
    refine At.write (g.body.site 0) 7 lo.toUInt64 rfl ?_
    refine At.write (g.body.site 1) 8 hi.toUInt64 rfl ?_
    refine At.write (g.body.site 2) 5 lo.toUInt64 rfl ?_
    refine At.write (g.body.site 3) 6 hi.toUInt64 rfl ?_
    exact At.rebase (loop g data valid lo hi low high) rfl
  obtain ⟨cost,_,_,_,ran,ys,rfl,rfl,rfl,post⟩ := out
  exact ⟨cost,ys,ran,post⟩

end Reverse

end ViveProofs.Libraries.Resident.Stable
