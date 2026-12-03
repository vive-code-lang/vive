-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Bound.Worker
import ViveProofs.Libraries.Resident.Stable.Rotate.Worker
import ViveProofs.Libraries.Resident.Stable.Model.Arrange

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

/-- The in-place fallback can have moved residents on refusal.
    In every outcome it preserves the relative order of tied keys. -/
structure Completed (w : Window) (data output : Storage) (lo hi : Nat) (ok : Bool) : Prop where
  valid : w.Valid output
  motion : Motion w.order lo hi (w.read data) (w.read output)
  sorted : ok = true → OrderedRange w.order lo hi (w.read output)
  refused : ok = false → w.mayRefuse

theorem Completed.yes {w : Window} (valid : w.Valid ys) (moves : Motion w.order lo hi (w.read data) (w.read ys))
    (sorted : OrderedRange w.order lo hi (w.read ys)) : Completed w data ys lo hi true :=
  ⟨valid,moves,fun _ => sorted,by simp⟩

theorem Completed.no {w : Window} (valid : w.Valid ys) (moves : Motion w.order lo hi (w.read data) (w.read ys))
    (deny : w.mayRefuse) : Completed w data ys lo hi false :=
  ⟨valid,moves,by simp,fun _ => deny⟩

theorem Completed.prior {w : Window} (end_ : Completed w ys zs lo hi ok)
    (moves : Motion w.order lo hi (w.read data) (w.read ys)) : Completed w data zs lo hi ok :=
  ⟨end_.valid,moves.trans end_.motion,end_.sorted,end_.refused⟩

namespace Splice

def code (cmp swap_ rot bound self : String) : List Instr :=
  [.step (.set 19 (.lit 0)) 1 1,
   .step (.set 20 (.lit 1)) 2 2,
   .step (.set 16 (.reg 4)) 3 3,
   .step (.set 17 (.reg 5)) 4 4,
   .step (.set 18 (.reg 6)) 5 5,
   .step (.cmp .eq (.reg 4) (.reg 5)) 36 6,
   .step (.cmp .eq (.reg 5) (.reg 6)) 36 7,
   .step (.bin .sub 7 (.reg 5) (.lit 1)) 8 8,
   .step (.call cmp [] [0, 1, 2, 3, 7, 17, 8] []) 9 37,
   .step (.cmp .eq (.reg 8) (.lit 2)) 10 36,
   .step (.drop 8) 11 11,
   .step (.bin .sub 9 (.reg 17) (.reg 4)) 12 12,
   .step (.bin .sub 10 (.reg 6) (.reg 17)) 13 13,
   .step (.cmp .eq (.reg 9) (.lit 1)) 14 17,
   .step (.cmp .eq (.reg 10) (.lit 1)) 15 17,
   .step (.call swap_ [] [0, 1, 2, 16, 17] []) 16 37,
   .ret true,
   .step (.bin .sub 11 (.reg 6) (.lit 1)) 18 18,
   .step (.call cmp [] [0, 1, 2, 3, 11, 16, 8] []) 19 37,
   .step (.cmp .eq (.reg 8) (.lit 0)) 20 22,
   .step (.call rot [] [0, 1, 2, 16, 17, 18] []) 21 37,
   .ret true,
   .step (.drop 8) 23 23,
   .step (.cmp .lt (.reg 10) (.reg 9)) 24 28,
   .step (.bin .shr 12 (.reg 9) (.lit 1)) 25 25,
   .step (.bin .add 13 (.reg 16) (.reg 12)) 26 26,
   .step (.call bound [] [0, 1, 2, 3, 17, 18, 13, 19, 14] []) 27 37,
   .jump 31,
   .step (.bin .shr 12 (.reg 10) (.lit 1)) 29 29,
   .step (.bin .add 14 (.reg 17) (.reg 12)) 30 30,
   .step (.call bound [] [0, 1, 2, 3, 16, 17, 14, 20, 13] []) 31 37,
   .step (.call rot [] [0, 1, 2, 13, 17, 14] []) 32 37,
   .step (.bin .sub 12 (.reg 14) (.reg 17)) 33 33,
   .step (.bin .add 15 (.reg 13) (.reg 12)) 34 34,
   .step (.call self [] [0, 1, 2, 3, 16, 13, 15] []) 35 37,
   .step (.call self [] [0, 1, 2, 3, 15, 14, 18] []) 36 37,
   .ret true,
   .ret false]

structure Layout (p : Checked) (helper : Target p) where
  cmp : Target p
  exchange : Target p
  rotate_ : Target p
  pivot : Target p
  body : Body helper.proc (code cmp.name exchange.name rotate_.name pivot.name helper.name) 14
  child_ : Child.Layout p cmp.proc
  swap_ : Body exchange.proc Exchange.code 2
  rotation : Rotate.Layout p rotate_.proc
  search : Bound.Layout p pivot.proc

def inspect (p : Checked) (t : Target p) : Option (Layout p t) := do
  let cmp ← target p t.proc 8
  let exchange ← target p t.proc 15
  let rot ← target p t.proc 20
  let pivot ← target p t.proc 26
  let body ← body? t.proc (code cmp.name exchange.name rot.name pivot.name t.name) 14
  return ⟨cmp,exchange,rot,pivot,body.down,← Child.read p cmp.proc,(← body? exchange.proc Exchange.code 2).down,
    ← Rotate.inspect p rot.proc,← Bound.inspect p pivot.proc⟩

structure Comparisons (g : Layout p t) (w : Window) : Prop where
  direct : Compares Window.cmpArgs p g.cmp.proc w
  search : Compares Window.cmpArgs p g.search.cmp.proc w

def args (w : Window) (data : Storage) (lo mid hi : Nat) := w.childArgs data ++ #[reg lo,reg mid,reg hi]

def base (w : Window) (data : Storage) (lo mid hi : Nat) (s : Bank) :=
  let vals := (((w.child data s).set 4 (reg lo)).set 5 (reg mid)).set 6 (reg hi)
  ((vals.set 8 none).set 13 none).set 14 none

def state (w : Window) (data : Storage) (lo mid hi : Nat) (s : Bank) :=
  let vals := (((base w data lo mid hi s).set 16 (reg lo)).set 17 (reg mid)).set 18 (reg hi)
  (vals.put 19 0).put 20 1

def lengths (w : Window) (data : Storage) (lo mid hi : Nat) (s : Bank) :=
  ((state w data lo mid hi s).set 9 (reg (mid-lo))).set 10 (reg (hi-mid))

def cuts (w : Window) (data : Storage) (lo mid hi a b : Nat) (s : Bank) :=
  ((state w data lo mid hi s).set 13 (reg a)).set 14 (reg b)

def split (w : Window) (data : Storage) (lo mid hi a b : Nat) (s : Bank) :=
  (cuts w data lo mid hi a b s).set 15 (reg (boundary a mid b))

def result (w : Window) (data : Storage) (lo mid hi : Nat) (m : Memory) : Post := fun ok out next =>
  ∃ ys, out = args w ys lo mid hi ∧ next = m ∧ Completed w data ys lo hi ok

structure Ready (w : Window) (data : Storage) (lo mid hi : Nat) : Prop where
  valid : w.Valid data
  facing : Facing w.order (w.read data) lo mid hi
  size : hi ≤ w.n

abbrev PC (p : Checked) (pol : RunPolicy) (t : Target p) := At p pol t.proc 21

def Merges (p : Checked) (pol : RunPolicy) (t : Target p) (w : Window) (m : Memory) (lo mid hi : Nat) :=
  ∀ data, Ready w data lo mid hi → ∃ fuel ok ys,
    Returns p pol fuel (Machine.frame t.proc (args w data lo mid hi)) m ok (args w ys lo mid hi) m ∧
      Completed w data ys lo hi ok

def Smaller (p : Checked) (pol : RunPolicy) (t : Target p) (w : Window) (m : Memory) (n : Nat) :=
  ∀ lo mid hi, hi-lo < n → Merges p pol t w m lo mid hi

theorem done {t : Target p} (site : t.proc.code[pc]? = some (.ret ok)) (saved : Prefix (args w ys lo mid hi) (packed 21 s))
    (post : Completed w data ys lo hi ok) : PC p pol t pc m s (result w data lo mid hi m) :=
  At.finish site _ saved ⟨ys,rfl,rfl,post⟩

theorem reject {w : Window} (g : Layout p t) (valid : w.Valid data) (no : w.mayRefuse)
    (saved : Prefix (args w data lo mid hi) (packed 21 s)) : PC p pol t 37 m s (result w data lo mid hi m) :=
  done (g.body.site 37) saved (.no valid .same no)

end Splice

end ViveProofs.Libraries.Resident.Stable
