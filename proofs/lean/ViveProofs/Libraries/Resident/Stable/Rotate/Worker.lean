-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Model.Rotate
import ViveProofs.Libraries.Resident.Stable.Rotate.Reverse

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Rotate

def code (reverse_ : String) : List Instr :=
  [.step (.cmp .lt (.reg 3) (.reg 4)) 1 5,
   .step (.cmp .lt (.reg 4) (.reg 5)) 2 5,
   .step (.call reverse_ [] [0, 1, 2, 3, 4] []) 3 6,
   .step (.call reverse_ [] [0, 1, 2, 4, 5] []) 4 6,
   .step (.call reverse_ [] [0, 1, 2, 3, 5] []) 5 6,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  rev : Target p
  body : Body q (code rev.name) 0
  worker : Reverse.Layout p rev.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 2
  return ⟨t,(← body? q (code t.name) 0).down,← Reverse.inspect p t.proc⟩

def args (w : Window) (data : Storage) (lo mid hi : Nat) := w.args data ++ #[reg lo,reg mid,reg hi]

def base (w : Window) (data : Storage) (lo mid hi : Nat) (s : Bank) :=
  (((w.bank data s).set 3 (reg lo)).set 4 (reg mid)).set 5 (reg hi)

def result (w : Window) (data : Storage) (lo mid hi : Nat) (m : Memory) : Post := fun ok out after =>
  ∃ ys, ok = true ∧ out = args w ys lo mid hi ∧ after = m ∧ w.Valid ys ∧
    Edits lo hi (w.read data) (w.read ys) ∧ w.read ys = w.read data ∘ rotate lo mid hi

variable {p : Checked} {q : CheckedProc} {w : Window} {pol : RunPolicy} {m : Memory} {lo mid hi : Nat} {data : Storage}
  (g : Layout p q) (valid : w.Valid data) (l : lo ≤ mid) (r : mid ≤ hi) (top : hi ≤ w.n)

include g valid l r in
private theorem done (one : mid = lo ∨ mid = hi) (held : Prefix (args w data lo mid hi) (packed 6 s)) :
    At p pol q 6 5 m s (result w data lo mid hi m) :=
  At.finish (g.body.site 5) _ held ⟨data,rfl,rfl,rfl,valid,.same,by rw [empty l r one]; rfl⟩

include g valid l r top

private theorem flip (s : Bank) :
    At p pol q 6 2 m (base w data lo mid hi s) (result w data lo mid hi m) := by
  obtain ⟨_,xs,one,v1,e1,t1⟩ := Reverse.worker (pol := pol) (m := m) g.worker valid l (Nat.le_trans r top)
  obtain ⟨_,ys,two,v2,e2,t2⟩ := Reverse.worker (pol := pol) (m := m) g.worker v1 r top
  obtain ⟨_,zs,three,v3,e3,t3⟩ := Reverse.worker (pol := pol) (m := m) g.worker v2 (Nat.le_trans l r) top
  have order : w.read zs = w.read data ∘ rotate lo mid hi := by
    rw [t3,t2,t1,← triple l r]
    rfl
  have moves := ((e1.extend (Nat.le_refl _) r).trans (e2.extend l (Nat.le_refl _))).trans e3
  refine At.call g.rev (g.body.site 2) (·.set 0 (w.root xs)) one rfl (restore_set rfl) ?_
  refine At.call g.rev (g.body.site 3) (·.set 0 (w.root ys)) two rfl (restore_set rfl) ?_
  refine At.call g.rev (g.body.site 4) (·.set 0 (w.root zs)) three rfl (restore_set rfl) ?_
  exact At.finish (g.body.site 5) (args w zs lo mid hi) rfl ⟨zs,rfl,rfl,rfl,v3,moves,order⟩

theorem worker : ∃ fuel ys, Returns p pol fuel (Machine.frame q (args w data lo mid hi)) m true (args w ys lo mid hi) m ∧
      w.Valid ys ∧ Edits lo hi (w.read data) (w.read ys) ∧ w.read ys = w.read data ∘ rotate lo mid hi := by
  have out : Produces p pol (Machine.frame q (args w data lo mid hi)) m (result w data lo mid hi m) := by
    have high := Nat.lt_of_le_of_lt top w.sized
    have middle := Nat.lt_of_le_of_lt r high
    have low := Nat.lt_of_le_of_lt l middle
    refine Produces.start g.body (s := base w data lo mid hi Bank.empty) (n := 6) ?_ rfl
    refine At.lt (g.body.site 0) low middle rfl rfl ?_ ?_
    · intro _
      refine At.lt (g.body.site 1) middle high rfl rfl ?_ ?_
      · intro _; exact flip g valid l r top Bank.empty
      · intro emptyRight; exact done g valid l r (.inr (by omega)) rfl
    · intro emptyLeft; exact done g valid l r (.inl (by omega)) rfl
  obtain ⟨fuel,_,_,_,ran,ys,rfl,rfl,rfl,post⟩ := out
  exact ⟨fuel,ys,ran,post⟩

end Rotate

end ViveProofs.Libraries.Resident.Stable
