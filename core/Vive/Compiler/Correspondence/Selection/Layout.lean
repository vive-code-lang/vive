-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operation

namespace Vive.Compiler.Correspondence.Selection
open Core

/-- An ordinary instruction, optionally preceded by ordered assignments.
    Aliasing hash operands need a fresh slot before the accumulator is reset. -/
structure Action where
  pre : List Op
  last : Instr

private def successor (code : Array Instr) (pc : Nat) :=
  match code[pc]? with | some (.step _ y _) => y | _ => pc

/-- PC numbers for additional assignments are immaterial. Their operands
    and order, and the final instruction including both edges, must match. -/
def Sequence (code : Array Instr) (pc : Nat) (last : Instr) : List Op → Prop
  | [] => code[pc]? = some last
  | op::ops =>
    let dst := successor code pc
    code[pc]? = some (.step op dst dst) ∧ Sequence code dst last ops

theorem Sequence.cons (s : Sequence code pc last (op::ops)) :
    ∃ dst, code[pc]? = some (.step op dst dst) ∧ Sequence code dst last ops := ⟨_,s⟩

theorem Sequence.prepend (hit : code[pc]? = some (.step op dst dst))
    (tail : Sequence code dst last rest) : Sequence code pc last (op :: rest) := by
  simp [Sequence,successor,hit,tail]

private abbrev Rows := Array (Nat × Instr)

private structure Batch where
  entries : Rows := #[]
  extra : Rows := #[]

private def carry (base pc : Nat) (extra : Rows) (op : Op) : Rows :=
  let next := base + extra.size + 1
  extra.push (pc,.step op next next)

private def place (base : Nat) (s : Batch) (act : Action) : Batch :=
  let pc := s.entries.size
  match act.pre with
  | [] => ⟨s.entries.push (pc,act.last),s.extra⟩
  | first :: tail =>
    let dst := base + s.extra.size
    let more := tail.foldl (carry base pc) s.extra
    ⟨s.entries.push (pc,.step first dst dst),more.push (pc,act.last)⟩

/-- Keep each entry PC. Append any remaining prelude and final instruction
    after the entries, all carrying the PC of the source action. -/
def layout (steps : Array Action) : Array (Nat × Instr) :=
  let batch := steps.foldl (place steps.size) {}
  batch.entries ++ batch.extra

def assemble (steps : Array Action) : Array Instr := (layout steps).map Prod.snd

private def Fits (code : Array Instr) (base : Nat) (rows : Rows) :=
  ∀ i row, rows[i]? = some row → code[base + i]? = some row.2

private theorem Fits.pop (all_ : Fits code base (rows.push row)) :
    Fits code base rows ∧ code[base + rows.size]? = some row.2 := by
  constructor
  · intro i x hit
    have small := (Array.getElem?_eq_some_iff.mp hit).1
    apply all_ i x
    simpa [Array.getElem?_push,small, Nat.ne_of_lt small] using hit
  · exact all_ rows.size row (by simp)

private theorem Fits.tail (ops : List Op)
    (h : Fits code base ((ops.foldl (carry base pc) rows).push (pc,last))) :
    Fits code base rows ∧ Sequence code (base + rows.size) last ops := by
  induction ops generalizing rows with
  | nil => exact h.pop
  | cons op rest ih =>
    obtain ⟨more,tail⟩ := ih (rows := carry base pc rows op) h
    obtain ⟨old,step⟩ := more.pop
    exact ⟨old,Sequence.prepend step (by simpa [carry,Nat.add_assoc] using tail)⟩

private def Batch.fits (s : Batch) (code : Array Instr) (base : Nat) :=
  Fits code 0 s.entries ∧ Fits code base s.extra

private theorem Batch.previous (s : Batch) (h : (place base s a).fits code base) :
    s.fits code base ∧ Sequence code s.entries.size a.last a.pre := by
  obtain ⟨pre,last⟩ := a
  cases pre with
  | nil =>
    obtain ⟨entries,hit⟩ := h.1.pop
    exact ⟨⟨entries,h.2⟩,by simpa [Sequence] using hit⟩
  | cons op rest =>
    obtain ⟨entries,head⟩ := h.1.pop
    obtain ⟨extra,tail⟩ := Fits.tail rest h.2
    exact ⟨⟨entries,extra⟩,Sequence.prepend (by simpa using head) tail⟩

private theorem Batch.advance (s : Batch) (act : Action) :
    (place base s act).entries.size = s.entries.size + 1 := by
  unfold place
  split <;> simp

private theorem Batch.size (xs : List Action) (s : Batch) :
    (xs.foldl (place base) s).entries.size = s.entries.size + xs.length := by
  induction xs generalizing s with
  | nil => simp
  | cons a rest ih => simp [ih,Batch.advance,Nat.add_assoc,Nat.add_comm]

private theorem Batch.sequences (xs : List Action) (s : Batch)
    (h : (xs.foldl (place base) s).fits code base) :
    s.fits code base ∧ ∀ i a, xs[i]? = some a → Sequence code (s.entries.size + i) a.last a.pre := by
  induction xs generalizing s with
  | nil => exact ⟨h,by simp⟩
  | cons a rest ih =>
    obtain ⟨more,tail⟩ := ih (place base s a) h
    obtain ⟨old,head⟩ := s.previous more
    refine ⟨old,?_⟩
    intro i next hit
    cases i with
    | zero => cases Option.some.inj hit; exact head
    | succ j => simpa [Batch.advance,Nat.add_assoc,Nat.add_comm] using tail j next hit

private theorem Batch.complete (s : Batch) :
    s.fits ((s.entries ++ s.extra).map Prod.snd) s.entries.size := by
  constructor
  · intro i row hit
    simp only [Nat.zero_add, Array.getElem?_map,Option.map_some',Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp hit).1,hit]
  · intro i row hit
    simp only [Array.getElem?_map, Option.map_some', Nat.add_sub_cancel_left,Array.getElem?_append_right (Nat.le_add_right s.entries.size i),hit]

/-- Starting at the original PC executes the whole prelude, then the
    original final instruction with both of its continuations intact. -/
theorem assemble_sequence {steps : Array Action} (hit : steps[pc]? = some action) :
    Sequence (assemble steps) pc action.last action.pre := by
  let batch := steps.toList.foldl (place steps.size) {}
  have size : batch.entries.size = steps.size := by
    unfold batch
    rw [Batch.size]
    simp
  have fits := batch.complete
  rw [size] at fits
  have path := (Batch.sequences steps.toList {} fits).2 pc action (by simpa using hit)
  simpa [assemble,layout,batch,←Array.foldl_toList] using path

/-- A source action can emit only its own assignments and final instruction. -/
abbrev Action.Emits (a : Action) (ins : Instr) :=
  ins = a.last ∨ ∃ op ∈ a.pre, ∃ dst, ins = .step op dst dst

private def Sourced (steps : Array Action) (rows : Rows) :=
  ∀ row ∈ rows.toList, ∃ a, steps[row.1]? = some a ∧ a.Emits row.2

private theorem Sourced.push (prev : Sourced steps rows) (hit : steps[pc]? = some a)
    (emits : a.Emits ins) : Sourced steps (rows.push (pc,ins)) := by
  simp only [Sourced,Array.push_toList,List.forall_mem_append,List.forall_mem_singleton]
  exact ⟨prev,a,hit,emits⟩

private theorem Sourced.carry (prev : Sourced steps rows) (hit : steps[pc]? = some a)
    (ops : List Op) (inside : ∀ op ∈ ops, op ∈ a.pre) :
    Sourced steps (ops.foldl (carry base pc) rows) := by
  induction ops generalizing rows with
  | nil => exact prev
  | cons op rest ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp inside
    exact ih (prev.push hit (.inr ⟨op,head,_,rfl⟩)) tail

private def Batch.sourced (s : Batch) (steps : Array Action) :=
  Sourced steps s.entries ∧ Sourced steps s.extra

private theorem Batch.add (prev : s.sourced steps) (hit : steps[s.entries.size]? = some a) :
    (place base s a).sourced steps := by
  obtain ⟨pre,last⟩ := a
  cases pre with
  | nil => exact ⟨prev.1.push hit (.inl rfl),prev.2⟩
  | cons op tail =>
    exact ⟨prev.1.push hit (.inr ⟨op,by simp,_,rfl⟩),
      (prev.2.carry hit tail (fun _ h => List.mem_cons_of_mem _ h)).push hit (.inl rfl)⟩

private theorem Batch.sources (xs : List Action) (s : Batch) (prev : s.sourced steps)
    (rest : ∀ i a, xs[i]? = some a → steps[s.entries.size + i]? = some a) :
    (xs.foldl (place base) s).sourced steps := by
  induction xs generalizing s with
  | nil => exact prev
  | cons a tail ih =>
    apply ih (place base s a) (Batch.add prev (rest 0 a rfl))
    intro i next hit
    simpa [Batch.advance,Nat.add_assoc,Nat.add_comm] using rest (i+1) next hit

/-- Every generated row retains the source PC of the action that emits it. -/
theorem layout_source (inside : row ∈ (layout steps).toList) :
    ∃ act, steps[row.1]? = some act ∧ act.Emits row.2 := by
  have placed := Batch.sources (base := steps.size) (steps := steps) steps.toList {}
    (by simp [Batch.sourced,Sourced]) (by simp)
  simp only [layout,←Array.foldl_toList,Array.toList_append,List.mem_append] at inside
  exact inside.elim (placed.1 row) (placed.2 row)

end Vive.Compiler.Correspondence.Selection
