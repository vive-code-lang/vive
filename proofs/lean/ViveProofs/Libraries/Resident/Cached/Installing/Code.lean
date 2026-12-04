-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Model.Plan
import ViveProofs.Libraries.Resident.Stable.Apply.Contract
import ViveProofs.Libraries.Resident.Sort.Mirror

namespace ViveProofs.Libraries.Resident.Cached

open Vive.Core Reference Library IndexedSort

namespace Installing

open Stable (Indices)
open KeySort.Direction (Class)

def code (install : String) : List Instr :=
  [.step (.unpack 3 [4, 5]) 1 1,
   .step (.cmp .eq (.reg 4) (.lit 2)) 6 2,
   .step (.drop 5) 3 3,
   .step (.cmp .eq (.reg 4) (.lit 0)) 9 4,
   .step (.reverseRange 0 (.reg 1) (.reg 2)) 5 11,
   .ret true,
   .step (.set 6 (.reg 2)) 7 7,
   .step (.call install [] [0, 1, 2, 5, 6] []) 8 10,
   .step (.drop 5) 9 9,
   .ret true,
   .step (.drop 5) 11 11,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  apply_ : Target p
  body : Body q (code apply_.name) 3
  step : Stable.Apply.Certificate p apply_.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 7
  return ⟨t,(← body? q (code t.name) 3).down,← Stable.Apply.inspect p t.proc⟩

def args (w : Window) (ys : Storage) (plan : Option Plan) := w.args ys ++ #[plan.map Plan.value]

def start (w : Window) (p : Plan) := (w.bank w.initial Bank.empty).set 3 (some p.value)
def state (w : Window) (plan : Plan) := ((w.bank w.initial Bank.empty).put 4 plan.tag.word).set 5 plan.indices.slot

structure Relocated (w : Window) (ys : Storage) (origin : Stable.IndexMap) : Prop where
  valid : w.Valid ys
  moves : Moves w.n (w.read w.initial) (w.read ys)
  exact_ : ∀ i, i < w.n → w.read ys i = w.read w.initial (origin i)

def placed (w : Window) (ys : Storage) (p : Plan) := Relocated w ys (p.index w.n)

def result (w : Window) (p : Plan) (m : Memory) : Post := fun ok fields next =>
  ∃ ys, ok = true ∧ fields = args w ys none ∧ next = p.retire m ∧ placed w ys p

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q 7

theorem same {w : Window} (ok : w.Valid w.initial) : placed w w.initial ⟨.forward,idx⟩ :=
  ⟨ok,.same,fun _ _ => rfl⟩

theorem reversed {w : Window} (ok : w.Valid ys) (match_ : w.read ys = Mirror.reflected (w.read w.initial) w.n) :
    placed w ys ⟨.reverse,idx⟩ := by
  refine ⟨ok,match_ ▸ Mirror.moves _ _,?_⟩
  intro i lt
  rw [match_]
  simp [Mirror.reflected,Mirror.index,lt,Plan.index,Stable.NaturalRun.position]

end Installing

end ViveProofs.Libraries.Resident.Cached
