-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.TableScans.Lookup
import Vive.Core.LiteralTable
import Vive.Source.Syntax

/-! Model a literal table as one sequence per authored line. Its
    payload concatenates the sequences, and each offset counts all
    elements of the preceding rows. Consecutive offsets coincide
    for an empty row. -/

namespace Vive.Compiler.Correspondence.Iteration
open Core

structure Table (g : Checked) (name : String) where
  worker : CheckedProc
  target : g.findProc? name = some worker
  accessor : TableScans.Lookup worker

def Table.read (g : Checked) (name : String) : Option (Table g name) := do
  match h : g.findProc? name with
  | none => none
  | some p => return ⟨p,h,← TableScans.lookup? p⟩

def Table.words (a : Table g n) := a.accessor.table.words

/-- The content of a selected literal worker. -/
structure Literal where
  name : String
  words : Array UInt64
  deriving Repr

def Literal.matchesWorker (a : Literal) (graph : Checked) (symbol := a.name) :=
  (Table.read graph symbol).map Table.words = some a.words

instance : Decidable (Literal.matchesWorker a g n) := by unfold Literal.matchesWorker; infer_instance

structure Row where
  dst : Nat
  offsets : Literal
  payload : Literal
  deriving Repr

def Row.bounds (row : Row) (key : Nat) : Option (Nat × Nat) := do
  let first ← row.offsets.words[key]?
  let limit ← row.offsets.words[key+1]?
  return (first.toNat,limit.toNat)

def Row.contents (row : Row) (key : Nat) : Option (List UInt64) :=
  (row.bounds key).map fun (lo,hi) => (row.payload.words.toList.drop lo).take (hi-lo)

def Row.parse (raw : Vive.Source.Declaration) : Result (WordWidth × List (List UInt64)) := do
  let ["table",name,layout] := raw.words | throw "expected a literal table declaration"
  let width ← tableWidth layout
  let rows ← raw.body.toList.mapM fun row => do
    let words ← WordTable.decodeRow name width {location := row.location,content := row.content}
    return words.toList
  return (width,rows)

def Row.decode (raw : Vive.Source.Declaration) : Result (List (List UInt64)) :=
  (Row.parse raw).map Prod.snd

def endpoints (start : Nat) : List (List α) → List Nat
  | [] => [start]
  | xs :: rest => start :: endpoints (start+xs.length) rest

private theorem first (rows : List (List α)) : (endpoints i rows)[0]? = some i := by cases rows <;> rfl

private def extract (offsets : List Nat) (payload : List α) (key : Nat) : Option (List α) := do
  let lo ← offsets[key]?
  let hi ← offsets[key+1]?
  return (payload.drop lo).take (hi-lo)

private theorem extract_flatten (rows : List (List α)) (pre : List α) (key : Nat) :
    extract (endpoints pre.length rows) (pre ++ rows.flatten) key = rows[key]? := by
  induction rows generalizing pre key with
  | nil => cases key <;> simp [endpoints,extract]
  | cons xs rows ih =>
    cases key with
    | zero => simp [endpoints,extract,first,Nat.add_sub_cancel_left]
    | succ k => simpa [endpoints,extract,List.append_assoc] using ih (pre ++ xs) k

def Row.packed (row : Row) (rows : List (List UInt64)) : Prop :=
  row.offsets.words.toList.map UInt64.toNat = endpoints 0 rows ∧
  row.payload.words.toList = rows.flatten

instance : Decidable (Row.packed row rows) := by unfold Row.packed; infer_instance

/-- A verified representation reconstructs exactly the authored line
    at any key, even when several adjacent lines are empty. -/
theorem Row.unpacked (row : Row) (correct : row.packed rows) (key : Nat) :
    row.contents key = rows[key]? := by
  have eq := extract_flatten rows [] key
  simp only [List.length_nil,List.nil_append,←correct.1,←correct.2] at eq
  rw [←eq]
  cases lo : row.offsets.words[key]? <;> cases hi : row.offsets.words[key+1]? <;>
    simp [contents,bounds,extract,lo,hi]

def Row.issued (row : Row) (tables : Std.HashMap String Vive.Source.Declaration) : Prop :=
  match tables[row.payload.name]? with
  | none => False
  | some d => match decode d with
    | .error _ => False
    | .ok rows => row.packed rows

instance : Decidable (Row.issued row tables) := by
  unfold Row.issued
  split
  · infer_instance
  · split <;> infer_instance

theorem Row.recovered (row : Row) (h : row.issued tables) :
    ∃ d rows, tables[row.payload.name]? = some d ∧ Row.decode d = .ok rows ∧
      ∀ key, row.contents key = rows[key]? := by
  unfold issued at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · exact ⟨_,_,by assumption,by assumption,row.unpacked h⟩

end Vive.Compiler.Correspondence.Iteration
