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

def entryCode (join_ : String) : List Instr :=
  [.step (.cmp .eq (.reg 4) (.reg 5)) 3 1,
   .step (.cmp .eq (.reg 5) (.reg 6)) 3 2,
   .step (.call join_ [] [0,1,2,3,4,5,6] []) 3 4,
   .ret true, .ret false]

def joinCode (cmp swap_ crossed : String) : List Instr :=
  [.step (.bin .sub 7 (.reg 5) (.lit 1)) 1 1,
   .step (.call cmp [] [0,1,2,3,7,5,8] []) 2 11,
   .step (.cmp .eq (.reg 8) (.lit 2)) 3 10,
   .step (.bin .sub 9 (.reg 5) (.reg 4)) 4 4,
   .step (.cmp .eq (.reg 9) (.lit 1)) 5 9,
   .step (.bin .sub 10 (.reg 6) (.reg 5)) 6 6,
   .step (.cmp .eq (.reg 10) (.lit 1)) 7 9,
   .step (.call swap_ [] [0,1,2,4,5] []) 8 11,
   .jump 10,
   .step (.call crossed [] [0,1,2,3,4,5,6] []) 10 11,
   .ret true, .ret false]

def code (cmp rot bound self : String) : List Instr :=
  [.step (.set 17 (.lit 1)) 1 1,
   .step (.set 18 (.lit 0)) 2 2,
   .step (.bin .sub 7 (.reg 6) (.lit 1)) 3 3,
   .step (.call cmp [] [0,1,2,3,7,4,8] []) 4 23,
   .step (.cmp .eq (.reg 8) (.lit 0)) 5 7,
   .step (.call rot [] [0,1,2,4,5,6] []) 6 23,
   .ret true,
   .step (.bin .sub 9 (.reg 5) (.reg 4)) 8 8,
   .step (.bin .sub 10 (.reg 6) (.reg 5)) 9 9,
   .step (.cmp .le (.reg 9) (.reg 10)) 10 14,
   .step (.bin .shr 13 (.reg 10) (.lit 1)) 11 11,
   .step (.bin .add 12 (.reg 5) (.reg 13)) 12 12,
   .step (.call bound [] [0,1,2,3,4,5,12,17,11] []) 13 23,
   .jump 17,
   .step (.bin .shr 14 (.reg 9) (.lit 1)) 15 15,
   .step (.bin .add 11 (.reg 4) (.reg 14)) 16 16,
   .step (.call bound [] [0,1,2,3,5,6,11,18,12] []) 17 23,
   .step (.call rot [] [0,1,2,11,5,12] []) 18 23,
   .step (.bin .sub 16 (.reg 12) (.reg 5)) 19 19,
   .step (.bin .add 15 (.reg 11) (.reg 16)) 20 20,
   .step (.call self [] [0,1,2,3,4,11,15] []) 21 23,
   .step (.call self [] [0,1,2,3,15,12,6] []) 22 23,
   .ret true, .ret false]

structure Layout (p : Checked) (helper : Target p) where
  join_ : Target p
  cmp : Target p
  exchange : Target p
  crossed : Target p
  rotate_ : Target p
  pivot : Target p
  entry : Body helper.proc (entryCode join_.name) 0
  joinBody : Body join_.proc (joinCode cmp.name exchange.name crossed.name) 4
  body : Body crossed.proc (code cmp.name rotate_.name pivot.name helper.name) 12
  child_ : Child.Layout p cmp.proc
  swap_ : Body exchange.proc Exchange.code 2
  rotation : Rotate.Layout p rotate_.proc
  search : Bound.Layout p pivot.proc

def inspect (p : Checked) (t : Target p) : Option (Layout p t) := do
  let join_ ← target p t.proc 2
  let cmp ← target p join_.proc 1
  let exchange ← target p join_.proc 7
  let crossed ← target p join_.proc 9
  let rot ← target p crossed.proc 5
  let pivot ← target p crossed.proc 12
  let entry ← body? t.proc (entryCode join_.name) 0
  let joinBody ← body? join_.proc (joinCode cmp.name exchange.name crossed.name) 4
  let body ← body? crossed.proc (code cmp.name rot.name pivot.name t.name) 12
  return ⟨join_,cmp,exchange,crossed,rot,pivot,entry.down,joinBody.down,body.down,← Child.read p cmp.proc,
    (← body? exchange.proc Exchange.code 2).down,← Rotate.inspect p rot.proc,← Bound.inspect p pivot.proc⟩

structure Comparisons (g : Layout p t) (w : Window) : Prop where
  direct : Compares Window.cmpArgs p g.cmp.proc w
  search : Compares Window.cmpArgs p g.search.cmp.proc w

def args (w : Window) (data : Storage) (lo mid hi : Nat) := w.childArgs data ++ #[reg lo,reg mid,reg hi]

def base (w : Window) (data : Storage) (lo mid hi : Nat) (s : Bank) :=
  (((w.child data s).set 4 (reg lo)).set 5 (reg mid)).set 6 (reg hi)

def state (w : Window) (data : Storage) (lo mid hi : Nat) (s : Bank) :=
  ((((base w data lo mid hi s).set 11 none).set 12 none).put 17 1).put 18 0

def lengths (w : Window) (data : Storage) (lo mid hi : Nat) (s : Bank) :=
  ((state w data lo mid hi s).set 9 (reg (mid-lo))).set 10 (reg (hi-mid))

def cuts (w : Window) (data : Storage) (lo mid hi a b : Nat) (s : Bank) :=
  ((state w data lo mid hi s).set 11 (reg a)).set 12 (reg b)

def split (w : Window) (data : Storage) (lo mid hi a b : Nat) (s : Bank) :=
  (cuts w data lo mid hi a b s).set 15 (reg (boundary a mid b))

def result (w : Window) (data : Storage) (lo mid hi : Nat) (m : Memory) : Post := fun ok out next =>
  ∃ ys, out = args w ys lo mid hi ∧ next = m ∧ Completed w data ys lo hi ok

structure Ready (w : Window) (data : Storage) (lo mid hi : Nat) : Prop where
  valid : w.Valid data
  facing : Facing w.order (w.read data) lo mid hi
  size : hi ≤ w.n

abbrev Layout.atJoin (g : Layout p t) (pol : RunPolicy) := At p pol g.join_.proc 11

abbrev Layout.atCrossed (g : Layout p t) (pol : RunPolicy) := At p pol g.crossed.proc 19

def Merges (p : Checked) (pol : RunPolicy) (t : Target p) (w : Window) (m : Memory) (lo mid hi : Nat) :=
  ∀ data, Ready w data lo mid hi → ∃ fuel ok ys,
    Returns p pol fuel (Machine.frame t.proc (args w data lo mid hi)) m ok (args w ys lo mid hi) m ∧
      Completed w data ys lo hi ok

def Smaller (p : Checked) (pol : RunPolicy) (t : Target p) (w : Window) (m : Memory) (n : Nat) :=
  ∀ lo mid hi, hi-lo < n → Merges p pol t w m lo mid hi

theorem done (site : q.code[pc]? = some (.ret ok)) (saved : Prefix (args w ys lo mid hi) (packed n s))
    (post : Completed w data ys lo hi ok) : At p pol q n pc m s (result w data lo mid hi m) :=
  At.finish site _ saved ⟨ys,rfl,rfl,post⟩

theorem reject {w : Window} (g : Layout p t) (valid : w.Valid data) (no : w.mayRefuse)
    (saved : Prefix (args w data lo mid hi) (packed 19 s)) : g.atCrossed pol 23 m s (result w data lo mid hi m) :=
  done (g.body.site 23) saved (.no valid .same no)

end Splice

end ViveProofs.Libraries.Resident.Stable
