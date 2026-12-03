-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Counted.Run
import Vive.C.Views.Worker.Writes

/-! Check a scoped loop against an ordinary control-flow graph. The
    index changes once before the latch and the bound stays fixed.
    In the ordinary graph a cached expression is computed from the
    current index. Each successor is checked at its original label. -/
namespace Vive.C.Views.Counted

def Loop.measure (t : Loop) :=
  Scalar.Expr.cond (.binary .gt (operand t.limit) (operand t.index))
    (.binary .sub (operand t.limit) (operand t.index)) (.literal .int 0)

def Loop.inputs (t : Loop) (vars : Vars) (i j : Nat) :=
  word? vars t.index = some i ∧ word? vars t.limit = some j ∧ i ≠ j ∧
    t.gate.count = t.measure ∧ 0 < t.gate.minimum ∧
    vars.all (fun v => v.name != "lap" && v.name != "laps" && !t.memo.any (·.name == v.name)) ∧
    t.memo.all (fun m => m.init == measured t.index m.stride)

instance : Decidable (Loop.inputs t vars i j) := by unfold Loop.inputs; infer_instance

def Loop.ordinary (t : Loop) (l : String) := l ≠ t.next ∧ l ≠ t.head ∧ t.tail l = false
instance : Decidable (Loop.ordinary t l) := by unfold Loop.ordinary; infer_instance

def retains (vars : Vars) (b : Block) (slot : Nat) := b.output.bind (number? vars) ≠ some slot
instance : Decidable (retains vars b i) := by unfold retains; infer_instance

def Loop.begin (t : Loop) : Statement → Prop
  | .jump l => t.ordinary l
  | _ => False
instance : Decidable (Loop.begin t b) := by unfold Loop.begin; split <;> infer_instance

def Loop.increment (t : Loop) : Block → Prop
  | .assign p x l => p = t.index ∧ x = bump t.index ∧ t.tail l
  | _ => False
instance : Decidable (Loop.increment t b) := by unfold Loop.increment; split <;> infer_instance

def Loop.work (t : Loop) (vars : Vars) (i j : Nat) (b : Block) :=
  t.increment b ∨ (retains vars b i ∧ retains vars b j ∧ ∀ l ∈ b.targets, t.ordinary l)
instance : Decidable (Loop.work t vars i j b) := by unfold Loop.work; infer_instance

def Loop.row (t : Loop) (w : Worker) (i j : Nat) (label : String) (b : Statement) :=
  let p := t.proposal label b
  w.fetch label = some p ∧
    (if label = t.head then t.begin b else t.tail label ∨ t.work w.vars i j p)
instance : Decidable (Loop.row t w i j label b) := by unfold Loop.row; infer_instance

def Loop.shape (t : Loop) (w : Worker) (i j : Nat) :=
  t.inputs w.vars i j ∧ t.has t.head ∧ t.tail t.head = false ∧ t.has t.exit = false ∧
    ∀ b ∈ t.rows, t.row w i j b.1 b.2
instance : Decidable (Loop.shape t w i j) := by unfold Loop.shape; infer_instance

theorem site {t : Loop} (valid : t.shape w i j) (hit : t.rows.lookup l = some b) : t.row w i j l b := by
  obtain ⟨_,_,rows,_⟩ := List.lookup_eq_some_iff.mp hit
  exact valid.2.2.2.2 (l,b) (by rw [rows]; simp)

end Vive.C.Views.Counted
