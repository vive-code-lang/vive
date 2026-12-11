-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.MethodBindings
import Vive.Analysis.Associations
import Std.Data.HashSet.Lemmas

/-! Source bindings and package providers use the same ordered method table.
    Read and replace rows by name during linking. Collect the newest updates
    once when publishing, followed by the untouched declarations in source order. -/
namespace Vive.Core

theorem MethodTable.lookup_replace (raw : MethodTable) (name key : String) (row : ProcedureBindings) :
    ((key,row)::raw.filter (·.1 != key)).lookup name = if name = key then some row else raw.lookup name := by
  by_cases eq : name = key
  · simp [eq]
  simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,if_neg eq]
  induction raw with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,r⟩ := p
    by_cases e : x = key
    · simp [e,List.lookup_cons,beq_eq_false_iff_ne.mpr eq,ih]
    · simp [e,List.lookup_cons,ih]

namespace Methods

private def overlay (base : MethodTable) : MethodTable → MethodTable
  | [] => base
  | row :: rest => row :: (overlay base rest).filter (·.1 != row.1)

private def collect (base : MethodTable) (seen : Std.HashSet String) (acc : MethodTable) : MethodTable → MethodTable
  | [] => acc.reverse ++ base.filter fun p => !seen.contains p.1
  | row :: rest =>
    let step := seen.containsThenInsert row.1
    collect base step.2 (if step.1 then acc else row :: acc) rest

private theorem collect_eq (base updates : MethodTable) (seen : Std.HashSet String) (acc : MethodTable) :
    collect base seen acc updates = acc.reverse ++ (overlay base updates).filter fun p => !seen.contains p.1 := by
  induction updates generalizing seen acc with
  | nil => rfl
  | cons row rest ih =>
    simp only [collect,ih,Std.HashSet.containsThenInsert_fst,Std.HashSet.containsThenInsert_snd,
      overlay,List.filter_cons,List.filter_filter]
    have next : (fun p : String × ProcedureBindings => !(seen.insert row.1).contains p.1) =
        (fun p => !seen.contains p.1 && p.1 != row.1) := by
      funext p
      rw [Std.HashSet.contains_insert,Bool.beq_comm (a := row.1),Bool.not_or,Bool.and_comm]
      rfl
    rw [next]
    cases seen.contains row.1 <;> simp

private def current (base updates : MethodTable) : MethodTable :=
  if updates.isEmpty then base else collect base {} [] updates

@[csimp] private theorem overlay_eq : overlay = current := by
  funext base updates
  cases updates <;> simp [current,collect_eq,overlay]

/-- Updates go to the front. Untouched imports retain their order. -/
structure Rows where
  base : MethodTable
  updates : MethodTable
  index : Std.HashMap String ProcedureBindings
  correct : ∀ n, index[n]? = (overlay base updates).lookup n

def Rows.table (r : Rows) := overlay r.base r.updates

def Rows.of (base : MethodTable) : Rows :=
  ⟨base, [], Analysis.Associations.extend {} base, by
    simp [Analysis.Associations.lookup_extend, overlay]⟩

@[simp] theorem Rows.table_of (base : MethodTable) : (Rows.of base).table = base := rfl

/-- Append the local signatures after imported rows. -/
def Rows.append (r : Rows) (extra : MethodTable) : Rows :=
  ⟨r.table ++ extra, [], Analysis.Associations.extend r.index extra, by
    simp [Analysis.Associations.lookup_extend, overlay, List.lookup_append, r.correct, Rows.table]⟩

def Rows.insert (r : Rows) (key : String) (row : ProcedureBindings) : Rows :=
  ⟨r.base, (key,row) :: r.updates, r.index.insert key row, by
    intro n
    simp only [Std.HashMap.getElem?_insert,overlay,MethodTable.lookup_replace,r.correct]
    rw [Bool.beq_comm (a := key)]
    simp⟩

def Rows.lookup (r : Rows) (n : String) := r.table.lookup n

private def indexed (r : Rows) (n : String) := r.index[n]?

@[csimp] private theorem lookup_eq : Rows.lookup = indexed := by
  funext r n
  exact (r.correct n).symm

end Methods
end Vive.Core
