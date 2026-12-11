-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Order
import Vive.Core.Methods

/-! Registration of byte literal regions and inherited method promises
    follows body checking. Erasing just those fields recovers the entire
    sequence of checked procedures preceding registration. -/

namespace Vive.Core.Admission

def unpool (s : Slot) :=
  match s.byteLiteral with
  | none => s
  | some lit => {s with byteSource := some (.literal {lit with region := 0})}

def beforePromising (d : Proc) := {d with locals := d.locals.map unpool,deadlockFree := false}

def undecorated (q : CheckedProc) := {q with decl := beforePromising q.decl}

private theorem unpool_reindex (s : Slot) (pool : ByteLiterals.Pool) :
    unpool (ByteLiterals.Order.reindex pool s) = unpool s := by
  unfold ByteLiterals.Order.reindex
  cases h : s.byteLiteral with
  | none => rfl
  | some b => simp only [unpool, h]; rfl

theorem intern_undecorated (p : Checked) :
    (ByteLiterals.intern p).procs.map undecorated = p.procs.map undecorated := by
  rw [ByteLiterals.Order.intern_eq]
  simp [undecorated, beforePromising, ByteLiterals.Order.relocate, List.map_map, Function.comp_def,
    unpool_reindex]

theorem inherit_undecorated (p : Checked) :
    (Methods.inheritPromises p).procs.map undecorated = p.procs.map undecorated := by
  unfold Methods.inheritPromises
  split <;> try rfl
  simp only [pure_bind]
  split <;> try rfl
  simp only [Id.run,bind,pure,List.map_map]
  apply List.map_congr_left
  intro q _
  simp only [Function.comp_apply]
  split <;> rfl

end Vive.Core.Admission
