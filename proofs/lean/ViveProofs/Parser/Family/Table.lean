-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Literal

/-! A named table in the current code scope binds the members of the
    selected group in their declaration order, each as a singleton row. -/
namespace ViveProofs.Parser.Family
open Vive.Surface

def ByName (codes : Frame.Codes) (tuple : Bool) (s : Cursor) (rows : Array (Array String)) (t : Cursor) :=
  let name := (token s).text
  name ≠ "[" ∧ Named s name ∧ tuple = false ∧ advance s = t ∧
    ∃ group, codes.group? name = some group ∧ rows = group.members.map (fun (word,_) => #[word])

def Table (scope : Option Frame.Codes) (tuple : Bool) (arity : Nat) (s : Cursor)
    (rows : Array (Array String)) (t : Cursor) :=
  Literal tuple arity s rows t ∨ ∃ codes, scope = some codes ∧ ByName codes tuple s rows t

theorem table_iff : Reads (Frame.Family.table scope tuple n) s rows t ↔ Table scope tuple n s rows t := by
  unfold Frame.Family.table Table
  cases scope with
  | none => simp [literal_iff]
  | some codes =>
    by_cases bracket : (token s).text = "["
    · simp [ByName,bracket,literal_iff,and_assoc,exists_and_left]
    · simp only [reads_bind,reads_peek,and_assoc,exists_and_left,exists_eq_left']
      simp [bracket,ByName,Literal,and_assoc,exists_and_left]
      cases tuple <;> cases codes.group? (token s).text <;> simp [eq_comm,and_comm]

theorem Table.span (h : Table scope tuple n s rows t) (positive : 0 < n) : Span s t ∧ s.pos < t.pos := by
  rcases h with lit | ⟨_,_,_,_,_,rfl,_⟩
  · exact lit.span positive
  · exact ⟨.advance,Nat.lt_succ_self _⟩

theorem Table.width (h : Table scope tuple n s rows t) (single : tuple = false → n = 1)
    (present : xs ∈ rows.toList) : xs.size = n := by
  rcases h with lit | ⟨_,_,_,_,plain,_,_,_,rfl⟩
  · obtain ⟨_,_,row⟩ := lit.row present
    exact row.1
  · simp only [Array.toList_map,List.mem_map] at present
    obtain ⟨⟨word,_⟩,_,rfl⟩ := present
    exact (single plain).symm

end ViveProofs.Parser.Family
