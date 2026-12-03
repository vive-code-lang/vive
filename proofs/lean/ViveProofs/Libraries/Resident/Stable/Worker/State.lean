-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Worker.Code
import ViveProofs.Libraries.Resident.Stable.Worker.Memory
import ViveProofs.Libraries.Resident.Sort.Mirror

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Sorting

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q 14

structure Outcome (w : Window) (pol : RunPolicy) (m : Memory) (ys : Storage) (ok : Bool) (after : Memory)
    extends Completed w w.initial ys 0 w.n ok where
  scratch : ∃ path : Scratch.Path, path.possible m pol w.n ∧ after = path.after m ∧
    (ok = false → path.fallback = true ∨ ys = w.initial)

def result (w : Window) (pol : RunPolicy) (m : Memory) : Post := fun ok slots final_ =>
  ∃ ys, slots = w.childArgs ys ∧ Outcome w pol m ys ok final_

theorem done {w : Window} (post : Outcome w pol m ys ok next)
    (site : q.code[pc]? = some (.ret ok)) (prefix_ : Prefix (w.childArgs ys) (packed 14 s)) :
    PC p pol q pc next s (result w pol m) := At.finish site _ prefix_ ⟨ys,rfl,post⟩

structure Parts (w : Window) where
  cut : Nat
  end_ : Nat
  left : Bool
  right : Bool
  active : cut < w.n
  first : RunEnd.Span w 0 w.n cut left
  next : RunEnd.Span w cut w.n end_ right

theorem Parts.nonempty (r : Parts w) : 0 < w.n := Nat.lt_of_le_of_lt (Nat.zero_le r.cut) r.active

theorem Parts.full (r : Parts w) (terminal : r.end_ = w.n) : RunEnd.Chain w r.right r.cut w.n := by
  have h := r.next.chain
  rwa [terminal] at h

def base (w : Window) (xs : Storage) (s : Bank) := ((w.child xs s).set 12 (reg w.n)).put 13 0

def view (w : Window) (s : Bank) := (base w w.initial s).set 4 (w.slice w.initial)

def entry (w : Window) (s : Bank) := ((((view w s).set 5 none).set 6 none).set 7 none).set 8 none

def one (w : Window) (cut : Nat) (back : Bool) (s : Bank) :=
  ((entry w s).set 5 (reg cut)).put 7 (RunEnd.bit back)

def parts (w : Window) (xs : Storage) (r : Parts w) (s : Bank) :=
  let vals := ((base w xs s).set 5 (reg r.cut)).set 6 (reg r.end_)
  (vals.put 7 (RunEnd.bit r.left)).put 8 (RunEnd.bit r.right)

def sharedView (w : Window) (r : Parts w) (s : Bank) := (parts w w.initial r s).set 4 (w.slice w.initial)

def buffers (w : Window) (r : Parts w) (xs ys : Indices) (s : Bank) := ((sharedView w r s).set 9 xs.slot).set 10 ys.slot

theorem test (site : q.code[pc]? = some (.step (.cmp .eq a (.lit 0)) y z))
    (read : readArg (packed n s) a = .ok (RunEnd.bit flag))
    (forward : flag = false → At p pol q n y m s P) (back : flag = true → At p pol q n z m s P) :
    At p pol q n pc m s P := by
  refine At.zero site _ read ?_ ?_
  · intro yes; apply forward; cases flag <;> simp_all [RunEnd.bit]
  · intro no; apply back; cases flag <;> simp_all [RunEnd.bit]

theorem ascending (h : NaturalRun.Chain ord xs false lo hi) : OrderedRange ord lo hi xs := by
  intro i j a b c
  by_cases eq : i = j
  · subst j; exact ord.refl _
  · exact h i j a (by omega) c

theorem forward {w : Window} (valid : w.Valid xs) (h : NaturalRun.Chain w.order (w.read xs) false lo hi) :
    Completed w xs xs lo hi true := .yes valid .same (ascending h)

theorem backward {w : Window} (valid : w.Valid ys) (h : NaturalRun.Chain w.order (w.read xs) true lo hi)
    (edits : Edits lo hi (w.read xs) (w.read ys)) (values : w.read ys = w.read xs ∘ reflect lo hi) :
    Completed w xs ys lo hi true := .yes valid (Reflect.motion h values edits) (values ▸ Reflect.ordered h)

end Sorting

end ViveProofs.Libraries.Resident.Stable
