-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Reader
import ViveProofs.Libraries.Slices.Instructions

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

open StructuralKeys (Plan Relation Answer bit)

def kind : Relation → StructuralKeys.Kind
  | .order => .compareRef
  | .equality => .equalRef

structure Keyed (op : Relation) (code : String → List Instr) (locals : Nat)
    (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) where
  helper : Target p
  body : Body q (code helper.name) locals
  witness : StructuralKeys.Witness rs p helper.proc (kind op) ty

namespace Keyed

variable {op : Relation}

abbrev key (g : Keyed op code_ locals rs p q ty) := g.witness.plan

def inspect (op : Relation) (template : String → List Instr) (locals pc : Nat)
    (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) : Option (Keyed op template locals rs p q ty) := do
  let helper ← target p q pc
  let body ← body? q (template helper.name) locals
  let witness ← (StructuralKeys.inspect rs p helper.proc (kind op) ty).toOption
  return ⟨helper,body.down,witness⟩

theorem relates (g : Keyed op code_ locals rs p q ty) : StructuralKeys.Related op p g.helper.proc g.key := by
  cases op <;> exact g.witness.meaning

theorem invoke (g : Keyed op code_ locals rs p caller ty)
    (site : q.code[pc]? = some (.step (.call g.helper.name [] [x,y,z] []) resume resume))
    (left : g.key.Ready a) (right : g.key.Ready b)
    (passed : ([x,y,z].map fun i => (packed n s)[i]!).toArray = pair a b 1)
    (received : ∀ r, ([x,y,z].map fun i => (packed n (s.put z r))[i]!).toArray = pair a b r)
    (next : ∀ r, Answer op g.key a b r → At p pol q n resume m (s.put z r) P) : At p pol q n pc m s P := by
  obtain ⟨_,r,run_,answer⟩ := g.relates pol m a b left right
  exact At.call g.helper site (·.put z r) run_ passed (by exact Nat.le_refl 3)
    (restore_set (by simp) (received r)) (next r answer)

end Keyed

def decision (slots : Option Value → Slots) (m : Memory) (answer : Prop) : Post := fun ok out t =>
  ∃ b, ok = true ∧ out = slots (word (bit b)) ∧ t = m ∧ (b = true ↔ answer)

def Decides (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory)
    (slots : Option Value → Slots) (answer : Prop) :=
  ∃ fuel b, Returns p pol fuel (Machine.frame q (slots none)) m true (slots (word (bit b))) m ∧ (b = true ↔ answer)

theorem decideResult (h : Produces p pol (Machine.frame q (slots none)) m (decision slots m answer)) :
    Decides p pol q m slots answer := by
  obtain ⟨cost,_,_,_,run_,b,rfl,rfl,rfl,done⟩ := h
  exact ⟨cost,b,run_,done⟩

end ViveProofs.Libraries.Slices
