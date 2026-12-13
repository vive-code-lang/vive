-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Model.Groups
import ViveProofs.Libraries.Resident.Workers.Insertion

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Gather

def code (insertion exchange : String) : List Instr :=
  [.step (.set 14 (.lit 0)) 1 1,
   .step (.set 8 (.reg 4)) 2 2,
   .step (.set 9 (.reg 4)) 3 3,
   .step (.cmp .lt (.reg 8) (.reg 5)) 4 15,
   .step (.bin .sub 10 (.reg 5) (.reg 8)) 5 5,
   .step (.select .lt 10 (.reg 10) (.lit 5) (.reg 10) (.lit 5)) 6 6,
   .step (.bin .add 11 (.reg 8) (.reg 10)) 7 7,
   .step (.call insertion [] [0, 1, 2, 3, 8, 11, 14, 7] []) 8 17,
   .step (.drop 7) 9 9,
   .step (.bin .shr 13 (.reg 10) (.lit 1)) 10 10,
   .step (.bin .add 12 (.reg 8) (.reg 13)) 11 11,
   .step (.call exchange [] [0, 1, 2, 9, 12] []) 12 17,
   .step (.bin .add 9 (.reg 9) (.lit 1)) 13 13,
   .step (.set 8 (.reg 11)) 14 14,
   .jump 3,
   .step (.set 6 (.reg 9)) 16 16,
   .ret true,
   .ret false]

def args (v : Window) (data : Storage) (lo hi : Nat) (pivotEnd : Option Nat) :=
  v.childArgs data ++ #[reg lo,reg hi,pivotEnd.bind reg]

private def entry (v : Window) (data : Storage) (lo hi : Nat) (s : Bank) :=
  ((((v.child data s).set 4 (reg lo)).set 5 (reg hi)).set 6 none).set 7 none

private def state (v : Window) (data : Storage) (lo hi i dst : Nat) (s : Bank) :=
  (((entry v data lo hi s).set 8 (reg i)).set 9 (reg dst)).put 14 0

def result (v : Window) (lo hi i dst : Nat) (data : Storage) (m : Memory) : Post := fun ok out exit =>
  ∃ ys stop, ok = stop.isSome ∧ out = args v ys lo hi stop ∧ exit = m ∧
    v.Valid ys ∧ (ok = false → v.mayRefuse) ∧ Groups v.order hi i dst (v.read data) stop (v.read ys)

variable {v : Window} (e : Engine p) (accepts : e.Accepts v)
  (body : Body q (code e.insertion.name e.swapAt.name) 8) (limit : hi ≤ v.n)

private def PC (v : Window) (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (lo hi i dst : Nat) (xs : Storage) :=
  ∀ b, At p pol q 15 3 m (state v xs lo hi i dst b) (result v lo hi i dst xs m)

include accepts body limit in
private theorem step (ready : v.Valid xs) (scanned : dst ≤ i) (low : i < hi)
    (next : ∀ zs, v.Valid zs → PC v p pol q m lo hi (i+width i hi) (dst+1) zs) (b : Bank) :
    At p pol q 15 4 m (state v xs lo hi i dst b) (result v lo hi i dst xs m) := by
  let n := width i hi
  have sized := v.sized
  have chunk : 0 < n ∧ i+n ≤ hi := by unfold n width; omega
  refine At.bin (body.site 4) (Library.word_sub (Nat.le_of_lt low)) rfl ?_
  refine selectMin (body.site 5) (left := hi-i) (right := 5) (by omega) (by decide) rfl rfl ?_
  refine At.bin (body.site 6) (add i n) rfl ?_
  obtain ⟨_,ok,ys,ran,live,deny,sorted⟩ := Insertion.sorts (lo := i) (hi := i+n) e accepts (by omega) (by omega) ready
  refine At.call e.insertion (body.site 7) (fun s => (s.set 0 (v.root ys)).set 7 (if ok then word 1 else none))
    ran rfl (restore_pair rfl) ?_
  cases ok with
  | false =>
    exact At.finish (body.site 17) (args v ys lo hi none) rfl ⟨ys,none,rfl,rfl,rfl,live,deny,.failed low sorted.edits⟩
  | true =>
    refine At.drop (body.site 8) 1 rfl ?_
    refine At.bin (body.site 9) (half (j := n) (by omega)) rfl ?_
    refine At.bin (body.site 10) (add i (n/2)) rfl ?_
    refine e.exchange (body.site 11) live (i := dst) (j := i+n/2) (by omega) (by omega) rfl (fun _ => rfl) ?_
    intro zs valid changed
    refine At.bin (body.site 12) (inc dst) rfl ?_
    refine At.set (body.site 13) (i+n).toUInt64 rfl (At.jump (body.site 14) ?_)
    apply At.weaken (At.rebase (next zs valid) rfl)
    rintro ok out t ⟨us,stop,tag,fields,mem,valid',deny',more⟩
    rw [changed] at more
    exact ⟨us,stop,tag,fields,mem,valid',deny',.next low sorted more⟩

include accepts body limit in
private theorem loop (ready : v.Valid xs) (scanned : dst ≤ i) (within : i ≤ hi) :
    PC v p pol q m lo hi i dst xs := by
  intro b
  have sized := v.sized
  refine At.lt (body.site 3) (i := i) (j := hi) (by omega) (by omega) rfl rfl ?_ ?_
  · intro inside
    refine step e accepts body limit ready scanned inside ?_ b
    intro zs valid
    exact loop valid (by unfold width; omega) (by unfold width; omega)
  · intro finished
    have same : i = hi := by omega
    refine At.set (body.site 15) dst.toUInt64 rfl ?_
    exact At.finish (body.site 16) (args v xs lo hi (some dst)) rfl ⟨xs,some dst,rfl,rfl,rfl,ready,by simp,by rw [same]; exact .done⟩
termination_by hi-i
decreasing_by unfold width; omega

include accepts body limit in
theorem run (ready : v.Valid xs) (ordered : lo ≤ hi) :
    Produces p pol (Machine.frame q (args v xs lo hi none)) m (result v lo hi lo lo xs m) := by
  refine beginWorker body (n := 15) (s := entry v xs lo hi Bank.empty) ?_
    (by simp only [args,Window.childArgs,Window.args,Array.toList_append]; rfl)
  refine At.set (body.site 0) 0 rfl ?_
  refine At.set (body.site 1) lo.toUInt64 rfl ?_
  refine At.set (body.site 2) lo.toUInt64 rfl ?_
  exact At.rebase (loop e accepts body limit ready (Nat.le_refl _) ordered) rfl

end Gather

end ViveProofs.Libraries.Resident
