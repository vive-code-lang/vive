-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Model.Rotate
import ViveProofs.Libraries.Resident.Stable.Rotate.Reverse

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Rotate

def code (reverse_ : String) : List Instr :=
  [.step (.set 6 (.reg 3)) 1 1,
   .step (.set 7 (.reg 4)) 2 2,
   .step (.set 8 (.reg 5)) 3 3,
   .step (.cmp .eq (.reg 3) (.reg 4)) 8 4,
   .step (.cmp .eq (.reg 4) (.reg 5)) 8 5,
   .step (.call reverse_ [] [0, 1, 2, 6, 7] []) 6 9,
   .step (.call reverse_ [] [0, 1, 2, 7, 8] []) 7 9,
   .step (.call reverse_ [] [0, 1, 2, 6, 8] []) 8 9,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  rev : Target p
  body : Body q (code rev.name) 3
  worker : Reverse.Layout p rev.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 5
  return ⟨t,(← body? q (code t.name) 3).down,← Reverse.inspect p t.proc⟩

def args (w : Window) (data : Storage) (lo mid hi : Nat) := w.args data ++ #[reg lo,reg mid,reg hi]

def base (w : Window) (data : Storage) (lo mid hi : Nat) (s : Bank) :=
  (((w.bank data s).set 3 (reg lo)).set 4 (reg mid)).set 5 (reg hi)

def state (w : Window) (data : Storage) (lo mid hi : Nat) (s : Bank) :=
  (((base w data lo mid hi s).set 6 (reg lo)).set 7 (reg mid)).set 8 (reg hi)

def result (w : Window) (data : Storage) (lo mid hi : Nat) (m : Memory) : Post := fun ok out after =>
  ∃ ys, ok = true ∧ out = args w ys lo mid hi ∧ after = m ∧ w.Valid ys ∧
    Edits lo hi (w.read data) (w.read ys) ∧ w.read ys = w.read data ∘ rotate lo mid hi

variable {p : Checked} {q : CheckedProc} {w : Window} {pol : RunPolicy} {m : Memory} {lo mid hi : Nat} {data : Storage}
  (g : Layout p q) (valid : w.Valid data) (l : lo ≤ mid) (r : mid ≤ hi) (top : hi ≤ w.n)

include g valid l r in
private theorem done (one : mid = lo ∨ mid = hi) (held : Prefix (args w data lo mid hi) (packed 9 s)) :
    At p pol q 9 8 m s (result w data lo mid hi m) :=
  At.finish (g.body.site 8) _ held ⟨data,rfl,rfl,rfl,valid,.same,by rw [empty l r one]; rfl⟩

include g valid l r top

private theorem flip (s : Bank) :
    At p pol q 9 5 m (state w data lo mid hi s) (result w data lo mid hi m) := by
  obtain ⟨_,xs,one,v1,e1,t1⟩ := Reverse.worker (pol := pol) (m := m) g.worker valid l (Nat.le_trans r top)
  obtain ⟨_,ys,two,v2,e2,t2⟩ := Reverse.worker (pol := pol) (m := m) g.worker v1 r top
  obtain ⟨_,zs,three,v3,e3,t3⟩ := Reverse.worker (pol := pol) (m := m) g.worker v2 (Nat.le_trans l r) top
  have order : w.read zs = w.read data ∘ rotate lo mid hi := by
    rw [t3,t2,t1,← triple l r]
    rfl
  have moves := ((e1.extend (Nat.le_refl _) r).trans (e2.extend l (Nat.le_refl _))).trans e3
  refine At.call g.rev (g.body.site 5) (·.set 0 (w.root xs)) one rfl (by exact Nat.le_refl 5) (restore_set (by simp) rfl) ?_
  refine At.call g.rev (g.body.site 6) (·.set 0 (w.root ys)) two rfl (by exact Nat.le_refl 5) (restore_set (by simp) rfl) ?_
  refine At.call g.rev (g.body.site 7) (·.set 0 (w.root zs)) three rfl (by exact Nat.le_refl 5) (restore_set (by simp) rfl) ?_
  exact At.finish (g.body.site 8) (args w zs lo mid hi) rfl ⟨zs,rfl,rfl,rfl,v3,moves,order⟩

theorem worker : ∃ fuel ys, Returns p pol fuel (Machine.frame q (args w data lo mid hi)) m true (args w ys lo mid hi) m ∧
      w.Valid ys ∧ Edits lo hi (w.read data) (w.read ys) ∧ w.read ys = w.read data ∘ rotate lo mid hi := by
  have out : Produces p pol (Machine.frame q (args w data lo mid hi)) m (result w data lo mid hi m) := by
    have high := Nat.lt_of_le_of_lt top w.sized
    have middle := Nat.lt_of_le_of_lt r high
    have low := Nat.lt_of_le_of_lt l middle
    refine Produces.start g.body (s := base w data lo mid hi Bank.empty) (n := 9) ?_ rfl
    refine At.write (g.body.site 0) 6 lo.toUInt64 rfl ?_
    refine At.write (g.body.site 1) 7 mid.toUInt64 rfl ?_
    refine At.write (g.body.site 2) 8 hi.toUInt64 rfl ?_
    refine testEq (g.body.site 3) rfl rfl low middle ?_ ?_
    · intro one; exact done g valid l r (.inl one.symm) rfl
    · intro _
      refine testEq (g.body.site 4) rfl rfl middle high ?_ ?_
      · intro one; exact done g valid l r (.inr one) rfl
      · intro _; exact flip g valid l r top Bank.empty
  obtain ⟨fuel,_,_,_,ran,ys,rfl,rfl,rfl,post⟩ := out
  exact ⟨fuel,ys,ran,post⟩

end Rotate

end ViveProofs.Libraries.Resident.Stable
