-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Model.Groups
import ViveProofs.Libraries.Resident.Workers.Insertion

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Gather

def code (insertion exchange : String) : List Instr :=
  [.step (.set 16 (.lit 0)) 1 1,
   .step (.set 14 (.reg 4)) 2 2,
   .step (.set 15 (.reg 5)) 3 3,
   .step (.set 8 (.reg 4)) 4 4,
   .step (.set 9 (.reg 4)) 5 5,
   .step (.cmp .lt (.reg 8) (.reg 5)) 6 17,
   .step (.bin .sub 10 (.reg 5) (.reg 8)) 7 7,
   .step (.select .lt 10 (.reg 10) (.lit 5) (.reg 10) (.lit 5)) 8 8,
   .step (.bin .add 11 (.reg 8) (.reg 10)) 9 9,
   .step (.call insertion [] [0, 1, 2, 3, 8, 11, 16, 7] []) 10 19,
   .step (.drop 7) 11 11,
   .step (.bin .shr 13 (.reg 10) (.lit 1)) 12 12,
   .step (.bin .add 12 (.reg 8) (.reg 13)) 13 13,
   .step (.call exchange [] [0, 1, 2, 9, 12] []) 14 19,
   .step (.bin .add 9 (.reg 9) (.lit 1)) 15 15,
   .step (.set 8 (.reg 11)) 16 16,
   .jump 5,
   .step (.set 6 (.reg 9)) 18 18,
   .ret true,
   .ret false]

def args (v : Window) (data : Storage) (lo hi : Nat) (pivotEnd : Option Nat) :=
  v.childArgs data ++ #[reg lo,reg hi,pivotEnd.bind reg]

private def entry (v : Window) (data : Storage) (lo hi : Nat) (s : Bank) :=
  ((((v.child data s).set 4 (reg lo)).set 5 (reg hi)).set 6 none).set 7 none

private def state (v : Window) (data : Storage) (lo hi i dst : Nat) (s : Bank) :=
  (((entry v data lo hi s).set 8 (reg i)).set 9 (reg dst)).put 16 0

def result (v : Window) (lo hi i dst : Nat) (data : Storage) (m : Memory) : Post := fun ok out exit =>
  ∃ ys stop, ok = stop.isSome ∧ out = args v ys lo hi stop ∧ exit = m ∧
    v.Valid ys ∧ (ok = false → v.mayRefuse) ∧ Groups v.order hi i dst (v.read data) stop (v.read ys)

private theorem clamp (site : q.code[pc]? = some (.step (.select .lt i (.reg i) (.lit 5) (.reg i) (.lit 5)) y z))
    (fits : k < UInt64.size) (read : readArg (packed n s) (.reg i) = .ok k.toUInt64)
    (next : At p pol q n y m (Bank.set s i (reg (min k 5))) P) : At p pol q n pc m s P := by
  refine At.write site i _ ?_ next
  have cmp : IR.Cmp.lt.eval k.toUInt64 5 = decide (k < 5) := Library.cmp_lt fits (b := 5) (by decide)
  have val : readArg (packed n s) (.lit 5) = .ok 5 := rfl
  by_cases low : k < 5
  · rw [Nat.min_eq_left (by omega)]
    simp [runOp,read,val,cmp,low,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]
  · rw [Nat.min_eq_right (by omega)]
    simp [runOp,read,val,cmp,low,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]

variable {v : Window} (e : Engine p) (accepts : e.Accepts v)
  (body : Body q (code e.insertion.name e.swapAt.name) 10) (limit : hi ≤ v.n)

private def PC (v : Window) (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (lo hi i dst : Nat) (xs : Storage) :=
  ∀ b, At p pol q 17 5 m (state v xs lo hi i dst b) (result v lo hi i dst xs m)

include accepts body limit in
private theorem step (ready : v.Valid xs) (scanned : dst ≤ i) (low : i < hi)
    (next : ∀ zs, v.Valid zs → PC v p pol q m lo hi (i+width i hi) (dst+1) zs) (b : Bank) :
    At p pol q 17 6 m (state v xs lo hi i dst b) (result v lo hi i dst xs m) := by
  let n := width i hi
  have sized := v.sized
  have chunk : 0 < n ∧ i+n ≤ hi := by unfold n width; omega
  refine At.compute (body.site 6) 10 (Library.word_sub (Nat.le_of_lt low)) rfl ?_
  refine clamp (body.site 7) (k := hi-i) (by omega) rfl ?_
  refine At.compute (body.site 8) 11 (add i n) rfl ?_
  obtain ⟨_,ok,ys,ran,live,deny,sorted⟩ := Insertion.sorts (lo := i) (hi := i+n) e accepts (by omega) (by omega) ready
  refine At.call e.insertion (body.site 9) (fun s => (s.set 0 (v.root ys)).set 7 (if ok then word 1 else none))
    ran rfl (by exact Nat.le_refl 8) (restore_two (by simp) (by simp) rfl) ?_
  cases ok with
  | false =>
    exact At.finish (body.site 19) (args v ys lo hi none) rfl ⟨ys,none,rfl,rfl,rfl,live,deny,.failed low sorted.edits⟩
  | true =>
    refine At.drop (body.site 10) 1 rfl rfl ?_
    refine At.compute (body.site 11) 13 (half (j := n) (by omega)) rfl ?_
    refine At.compute (body.site 12) 12 (add i (n/2)) rfl ?_
    refine e.exchange (body.site 13) live (i := dst) (j := i+n/2) (by omega) (by omega) rfl (fun _ => rfl) ?_
    intro zs valid changed
    refine At.compute (body.site 14) 9 (inc dst) rfl ?_
    refine At.write (body.site 15) 8 (i+n).toUInt64 rfl (At.jump (body.site 16) ?_)
    apply At.weaken (At.rebase (next zs valid) rfl)
    rintro ok out t ⟨us,stop,tag,fields,mem,valid',deny',more⟩
    rw [changed] at more
    exact ⟨us,stop,tag,fields,mem,valid',deny',.next low sorted more⟩

include accepts body limit in
private theorem loop (ready : v.Valid xs) (scanned : dst ≤ i) (within : i ≤ hi) :
    PC v p pol q m lo hi i dst xs := by
  intro b
  have sized := v.sized
  refine At.lt (body.site 5) (i := i) (j := hi) (by omega) (by omega) rfl rfl ?_ ?_
  · intro inside
    refine step e accepts body limit ready scanned inside ?_ b
    intro zs valid
    exact loop valid (by unfold width; omega) (by unfold width; omega)
  · intro finished
    have same : i = hi := by omega
    refine At.write (body.site 17) 6 dst.toUInt64 rfl ?_
    exact At.finish (body.site 18) (args v xs lo hi (some dst)) rfl ⟨xs,some dst,rfl,rfl,rfl,ready,by simp,by rw [same]; exact .done⟩
termination_by hi-i
decreasing_by unfold width; omega

include accepts body limit in
theorem run (ready : v.Valid xs) (ordered : lo ≤ hi) :
    Produces p pol (Machine.frame q (args v xs lo hi none)) m (result v lo hi lo lo xs m) := by
  refine beginWorker body (n := 17) (s := entry v xs lo hi Bank.empty) ?_
    (by simp only [args,Window.childArgs,Window.args,Array.toList_append]; rfl)
  refine At.write (body.site 0) 16 0 rfl ?_
  refine At.write (body.site 1) 14 lo.toUInt64 rfl ?_
  refine At.write (body.site 2) 15 hi.toUInt64 rfl ?_
  refine At.write (body.site 3) 8 lo.toUInt64 rfl ?_
  refine At.write (body.site 4) 9 lo.toUInt64 rfl ?_
  exact At.rebase (loop e accepts body limit ready (Nat.le_refl _) ordered) rfl

end Gather

end ViveProofs.Libraries.Resident
