-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Core.Methods.Rows

namespace Vive.Core.Methods

/-- A source binding installs one concrete tuple, open receiver or
    generic family in the selected procedure's row. -/
inductive Binding where
  | tuple (types : List Ty) (target : String)
  | receiver (type : Ty) (target : String)
  | family (name : String) (target : InterfaceImpl)

@[inline] def Binding.insert (row : ProcedureBindings) : Binding → ProcedureBindings
  | .tuple ts t => {row with targets := (ts,t)::row.targets}
  | .receiver ty t => {row with receivers := (ty,t)::row.receivers}
  | .family key f => {row with families := (key,f)::row.families}

private abbrev Targets := Std.HashMap (List Ty) String

private def current (r : Rows) (m : Proc) :=
  (r.lookup m.name).getD {hasDefault := !m.isMethod}

private def Accurate (row : ProcedureBindings) (index : Option Targets) :=
  ∀ slots, index = some slots → ∀ ts, slots[ts]? = row.targets.lookup ts

/-- Keep partial tuple indexes separate from the published method rows. -/
structure Registry where
  rows : Rows
  targets : Std.HashMap String Targets
  correct : ∀ m, Accurate (current rows m) targets[m.name]?

def Registry.of (rows : Rows) : Registry :=
  ⟨rows, {}, by simp [Accurate]⟩

def Registry.row (r : Registry) (m : Proc) := current r.rows m

def Registry.target? (r : Registry) (m : Proc) (ts : List Ty) :=
  (r.row m).targets.lookup ts

private def indexed (r : Registry) (m : Proc) (ts : List Ty) :=
  match r.targets[m.name]? with
  | some slots => slots[ts]?
  | none => (r.row m).targets.lookup ts

@[csimp] private theorem target_eq : Registry.target? = indexed := by
  funext r m ts
  unfold indexed
  cases h : r.targets[m.name]? with
  | none => rfl
  | some slots => exact (r.correct m slots h ts).symm

/-- Leave single bindings and untouched imports unindexed. Once a row
    grows, seed it from every prior target in first-match order. -/
private def add (old : ProcedureBindings) (entry : Binding) (prev : Option Targets) :=
  match entry with
  | .tuple ts target =>
    if old.targets.tail.isEmpty then none else
    let slots := prev.getD (Analysis.Associations.extend {} old.targets)
    some (slots.insert ts target)
  | _ => prev

private theorem add_correct (prior : Accurate old prev) :
    Accurate (Binding.insert old entry) (add old entry prev) := by
  cases entry with
  | receiver | family => exact prior
  | tuple key target =>
    intro slots hit ts
    simp only [add] at hit
    split at hit <;> try contradiction
    cases Option.some.inj hit
    simp only [Binding.insert, List.lookup_cons, Std.HashMap.getElem?_insert]
    rw [Bool.beq_comm (a := key)]
    cases ts == key <;> simp only [Bool.false_eq_true, ↓reduceIte]
    cases prev with
    | none => simp [Analysis.Associations.lookup_extend]
    | some slots => exact prior slots rfl ts

/-- Publish the ordered row and update its exact-tuple index together. -/
def Registry.install (r : Registry) (m : Proc) (entry : Binding) : Registry :=
  let old := r.row m
  let row := Binding.insert old entry
  ⟨r.rows.insert m.name row, r.targets.alter m.name (add old entry), by
    intro q
    have next : (r.rows.insert m.name row).lookup q.name =
        if q.name = m.name then some row else r.rows.lookup q.name :=
      MethodTable.lookup_replace ..
    rw [Std.HashMap.getElem?_alter, current, next]
    by_cases same : q.name = m.name
    · simpa [same] using add_correct (entry := entry) (r.correct m)
    · simpa [same, Ne.symm same, current] using r.correct q⟩

end Vive.Core.Methods
