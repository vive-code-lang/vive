-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Literal
import ViveProofs.CoreSyntax.Layouts.Order

/-! A named table in the current code scope binds the members of the
    selected group in declaration order. Tuple rows include every column. -/
namespace ViveProofs.Parser.Family
open Vive.Surface

private theorem mapped {xs : Array α} {f : α → Except String β} (ok : xs.mapM f = .ok ys) :
    ys.size = xs.size ∧ ∀ (i : Nat) y, ys[i]? = some y → ∃ x, xs[i]? = some x ∧ f x = .ok y := by
  have paired := CoreSyntax.Layouts.Matches.array (rule := fun x y => f x = .ok y) (fun _ _ h => h) ok
  refine ⟨paired.length.symm,?_⟩
  intro i y hit
  simpa using paired.index (i := i) (b := y) (by simpa using hit)

/-- Successful column resolution preserves declaration order and binds
    exactly one entry per name in the static iteration. -/
theorem bindings_shape (h : Frame.CodeColumns.bindings codes group n = .ok rows) :
    rows.size = group.members.size ∧ ∀ (i : Nat) row, rows[i]? = some row →
      row.size = n ∧ row[0]? = group.members[i]?.map Prod.fst := by
  unfold Frame.CodeColumns.bindings at h
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := Vive.Core.Result.bind_ok h
  obtain ⟨fields,_,h⟩ := Vive.Core.Result.bind_ok h
  dsimp only at h
  split at h <;> try contradiction
  rename_i arity
  simp only [pure_bind] at h
  obtain ⟨len,paired⟩ := mapped h
  refine ⟨by simpa using len,?_⟩
  intro i row rowAt
  obtain ⟨⟨⟨name,k⟩,j⟩,nameAt,entry⟩ := paired i row rowAt
  dsimp only at entry
  split at entry <;> try contradiction
  rename_i width
  obtain ⟨cells,ok,eq⟩ := Vive.Core.Result.bind_ok entry
  cases Except.ok.inj eq
  have count := (mapped ok).1
  simp only [beq_iff_eq] at arity width
  constructor
  · simp [Array.size_append,count,Array.size_zip,width,arity,Nat.add_comm]
  · rw [Array.getElem?_zipIdx] at nameAt
    obtain ⟨_,idx,eq⟩ := Option.map_eq_some.mp nameAt
    cases eq
    simp [idx]
    rw [Array.getElem?_append_left (by simp)]; simp

def ByName (codes : Frame.Codes) (tuple : Bool) (arity : Nat) (s : Cursor) (rows : Array (Array String)) (t : Cursor) :=
  let name := (token s).text
  name ≠ "[" ∧ Named s name ∧ advance s = t ∧
    ∃ group, codes.group? name = some group ∧
      if tuple then Frame.CodeColumns.bindings codes group arity = .ok rows
      else rows = group.members.map (fun (word,_) => #[word])

def Table (scope : Option Frame.Codes) (tuple : Bool) (arity : Nat) (s : Cursor)
    (rows : Array (Array String)) (t : Cursor) :=
  Literal tuple arity s rows t ∨ ∃ codes, scope = some codes ∧ ByName codes tuple arity s rows t

theorem table_iff : Reads (Frame.Family.table scope tuple n) s rows t ↔ Table scope tuple n s rows t := by
  unfold Frame.Family.table Table
  cases scope with
  | none => simp [literal_iff]
  | some codes =>
    by_cases bracket : (token s).text = "["
    · simp [ByName,bracket,literal_iff,and_assoc,exists_and_left]
    · simp only [reads_bind,reads_peek,and_assoc,exists_and_left,exists_eq_left']
      simp [bracket,ByName,Literal,and_assoc,exists_and_left]
      cases codes.group? (token s).text with
      | none => simp
      | some group =>
        cases tuple
        · simp [eq_comm,and_comm]
        · cases eq : Frame.CodeColumns.bindings codes group n <;> simp [eq,eq_comm,and_comm]

theorem Table.span (h : Table scope tuple n s rows t) (positive : 0 < n) : Span s t ∧ s.pos < t.pos := by
  rcases h with lit | ⟨_,_,_,_,rfl,_⟩
  · exact lit.span positive
  · exact ⟨.advance,Nat.lt_succ_self _⟩

theorem Table.width (h : Table scope tuple n s rows t) (single : tuple = false → n = 1)
    (present : xs ∈ rows.toList) : xs.size = n := by
  rcases h with lit | ⟨_,_,_,_,_,_,_,shape⟩
  · obtain ⟨_,_,row⟩ := lit.row present
    exact row.1
  · cases tuple
    · simp only [Bool.false_eq_true,↓reduceIte] at shape
      subst rows
      simp only [Array.toList_map,List.mem_map] at present
      obtain ⟨⟨word,_⟩,_,rfl⟩ := present
      exact (single rfl).symm
    · obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp present
      exact ((bindings_shape shape).2 i xs (by simpa using hit)).1

end ViveProofs.Parser.Family
