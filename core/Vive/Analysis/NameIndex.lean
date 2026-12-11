-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Lemmas

namespace Vive.Analysis

structure NameIndex (α : Type) where
  get : String → α

/-- Look up a batch of names in declaration order, even before uniqueness is checked. -/
abbrev NameIndex.first (key : α → String) (items : List α) : NameIndex (Option α) :=
  ⟨fun name => items.find? (fun item => key item == name)⟩

private def preparedLookup (key : α → String) (items : List α) : NameIndex (Option α) :=
  let slots := items.foldr (fun item (m : Std.HashMap String α) => m.insert (key item) item)
    (.emptyWithCapacity items.length)
  ⟨fun name => slots[name]?⟩

@[csimp] private theorem NameIndex.first_eq : @NameIndex.first = @preparedLookup := by
  funext α key items
  unfold NameIndex.first preparedLookup
  congr 1
  funext name
  generalize items.length = capacity
  induction items with
  | nil => simp
  | cons item rest ih =>
    simp only [List.foldr_cons,Std.HashMap.getElem?_insert,List.find?_cons]
    cases (key item == name) <;> simp [ih]

/-- Reject a repeated declaration while building the shared lookup for further checks. -/
@[specialize] def NameIndex.checked (what : String) (key : α → String) (items : List α) :
    Except String (NameIndex (Option α)) :=
  go (.emptyWithCapacity items.length) items
where
  @[specialize] go (seen : Std.HashMap String α) : List α → Except String (NameIndex (Option α))
    | [] => .ok ⟨fun name => seen[name]?⟩
    | x :: xs =>
      let name := key x
      let (present,seen) := seen.containsThenInsert name x
      if present then .error s!"duplicate {what} '{name}'" else go seen xs

namespace NameIndex

private def lookup (key : α → String) (seen : Std.HashMap String α) (xs : List α) : NameIndex (Option α) :=
  ⟨fun n => seen[n]? <|> (first key xs).get n⟩

private theorem lookup_insert (key : α → String) (t : Std.HashMap String α) (fresh : t.contains (key x) = false) :
    lookup key (t.insert (key x) x) xs = lookup key t (x :: xs) := by
  unfold lookup first
  congr 1
  funext n
  rw [Std.HashMap.getElem?_insert]
  by_cases same : key x = n
  · subst n
    simp [Std.HashMap.getElem?_eq_none_of_contains_eq_false fresh]
  · simp [same]

private theorem checked_go_iff (what : String) (key : α → String) (seen : Std.HashMap String α) (xs : List α) :
    checked.go what key seen xs = .ok index ↔ (xs.map key).Nodup ∧
      (∀ x ∈ xs, seen.contains (key x) = false) ∧ lookup key seen xs = index := by
  induction xs generalizing seen with
  | nil => simp [checked.go,lookup,first]
  | cons x xs ih =>
    simp only [checked.go,Std.HashMap.containsThenInsert_fst,Std.HashMap.containsThenInsert_snd,
      List.map_cons,List.nodup_cons,List.forall_mem_cons]
    cases present : seen.contains (key x)
    · simp only [Bool.false_eq_true,if_false,ih,lookup_insert key seen present,Std.HashMap.contains_insert,
        Bool.or_eq_false_iff,beq_eq_false_iff_ne,true_and]
      constructor
      · rintro ⟨names,rest,lookup⟩
        exact ⟨⟨fun m => by obtain ⟨y,mem,eq⟩ := List.mem_map.mp m; exact (rest y mem).1 eq.symm,names⟩,
          fun y mem => (rest y mem).2,lookup⟩
      · rintro ⟨⟨fresh,names⟩,rest,lookup⟩
        exact ⟨names,fun y mem => ⟨fun eq => fresh (List.mem_map.mpr ⟨y,mem,eq.symm⟩),rest y mem⟩,lookup⟩
    · simp

/-- The index admits exactly the keys with no repeats and agrees with a source-order search. -/
theorem checked_iff {key : α → String} :
    checked what key items = .ok index ↔ (items.map key).Nodup ∧ first key items = index := by
  simp [checked,checked_go_iff,lookup,first]

end NameIndex
end Vive.Analysis
