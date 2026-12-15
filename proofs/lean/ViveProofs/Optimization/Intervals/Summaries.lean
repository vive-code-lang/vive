-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Intervals.Arguments
import ViveProofs.Optimization.WordFacts.Physical.Arguments

namespace ViveProofs.Optimization.Intervals
open Vive.Core Reference
open Vive.Compiler.Optimization.Intervals

open WordFacts.Physical (received_whole)

private theorem prior (h : Holds fs s) : Holds (join fs other) s := by
  intro p mem v read
  obtain ⟨t,m,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some.mp hit
  exact SSA.WordFacts.joined_left (h t m _ ⟨read.1,fun eq => read.2 (by simp [eq])⟩)

def common : List Row → Row
  | [] => []
  | row :: more => more.foldl join row

private theorem retains (a : Row) (rows : List Row) (h : Holds a s ∨ ∃ x ∈ rows, Holds x s) :
    Holds (rows.foldl join a) s := by
  induction rows generalizing a with
  | nil => simpa using h
  | cons r rs ih =>
    apply ih
    rcases h with good | ⟨x,mem,g⟩
    · exact .inl (prior good)
    rcases List.mem_cons.mp mem with rfl | there
    · exact .inl (incoming g)
    · exact .inr ⟨x,there,g⟩

theorem shared (xs : List Row) (h : ∃ x ∈ xs, Holds x s) : Holds (common xs) s := by
  cases xs with
  | nil => simp at h
  | cons x xs =>
    obtain ⟨a,mem,h⟩ := h
    apply retains
    rcases List.mem_cons.mp mem with rfl | there
    · exact .inl h
    · exact .inr ⟨_,there,h⟩

/-- The return slots must satisfy only the facts shared by exits
that reach this continuation. Include both statuses at a shared PC. -/
def exits (callee : CheckedProc) (table : Option Table) (yes no dst : Nat) : Row :=
  common (callee.code.toList.zipIdx.filterMap fun
    | (.ret ok,pc) => if (if ok then yes else no) == dst then atPC table pc else none
    | _ => none)

theorem reply {q : CheckedProc} (out : ∃ row, atPC t pc = some row ∧ Holds row s)
    (ret : q.code[pc]? = some (.ret ok)) : Holds (exits q t y n (if ok then y else n)) s := by
  obtain ⟨row,hit,valid⟩ := out
  apply shared
  have loc : (IR.Instruction.ret ok, pc) ∈ q.code.toList.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by simpa using ret)
  exact ⟨row,List.mem_filterMap.mpr ⟨_,loc,by simp [hit]⟩,valid⟩

/-- Only the last formal with an actual home can establish its new value. -/
def project (row : Row) (args : List Nat) : Row :=
  row.filterMap fun p => do
    let i := p.slot
    let home ← args[i]?
    if (args.drop (i+1)).contains home then none else some {p with slot := home}

abbrev returned (s : Slots) (ids : List Nat) (parents : List (Nat × ByteView)) (out : Slots) :=
  restoreArgs (moveArgs s ids) ids (restoreParents parents out)

theorem restore (f : Holds row out) : Holds (project row args) (returned s args parents out) := by
  intro p mem x hit
  obtain ⟨r,inside,loc⟩ := List.mem_filterMap.mp mem
  obtain ⟨j,binding,place⟩ := Option.bind_eq_some.mp loc
  split at place <;> try contradiction
  rename_i last
  cases place
  obtain ⟨item,slot,value⟩ := Result.bind_ok hit.1
  have whole : ∀ view, item ≠ .byteView view := by intro view eq; subst item; contradiction
  have got := received_whole whole binding (by simpa using last) (Slots.present.mp (liveAt_iff.mp slot))
  apply f _ inside _
  exact hit.move (got.trans (Slots.present.mp (liveAt_iff.mp slot)).symm)

end ViveProofs.Optimization.Intervals
