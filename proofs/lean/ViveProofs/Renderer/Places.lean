-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Operands
import ViveProofs.Text.Map
import ViveProofs.Grammar.Identifier
import ViveProofs.Wire.Decimal

/-! The C destinations of physical slots use generated ASCII names,
    optional indirection, parentheses and numbered record fields. -/
namespace ViveProofs.Renderer.Places
open Vive.Core.Native
open Grammar.Lexical

private def Continuation (suffix : String) := ∀ c ∈ suffix.toList, Subsequent c false

private theorem chars (x y : String) : (x ++ y).toList = x.toList ++ y.toList := rfl

private theorem affix (h : Name stem) (cont : Continuation suffix) : Name (stem ++ suffix) := by
  unfold Name at *
  rw [chars]
  cases eq : stem.toList with
  | nil => rw [eq] at h; contradiction
  | cons a rest =>
    rw [eq] at h
    refine ⟨h.1,fun x hit => ?_⟩
    exact (List.mem_append.mp hit).elim (h.2 x) (cont x)

private theorem decimal (n : Nat) : Continuation (toString n) := by
  have digits := Wire.Numeral.rendered n
  intro c h
  exact .inr (.inl (by simpa [Char.isDigit] using digits.digits c h))

private theorem sanitized (s : String) : Continuation (readableSuffix s) := by
  intro c hit
  rw [readableSuffix,Text.map_chars] at hit
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp hit
  split
  · rename_i ok
    exact (subsequent_iff _ false).mp (by simp [ok])
  · exact .inl (.inr (.inr rfl))

theorem numbered (h : Name stem) (n : Nat) : Name (stem ++ toString n) := affix h (decimal n)

theorem slot (e : Emitter) (i : Nat) (h : Name stem) : Name (e.slotName stem i) := by
  have base := numbered h i
  unfold Emitter.slotName
  dsimp only
  split
  · exact base
  · exact affix (affix base (by simp [Continuation,Subsequent,Initial,String.toList])) (sanitized _)

/-- The fragment of C lvalue syntax used for a slot destination. -/
inductive Place : String → Prop
  | name (h : Name n) : Place n
  | deref (h : Name n) : Place ("(*" ++ n ++ ")")
  | field (base : Place p) (i : Nat) : Place (p ++ ".f" ++ toString i)
  | group (base : Place p) : Place ("(" ++ p ++ ")")

private theorem recordFields {P : String → Prop} (fields : List Nat) (p : P s)
    (field : ∀ {s}, P s → ∀ n : Nat, P (s ++ ".f" ++ toString n)) :
    P (fields.foldl (fun s i => s ++ ".f" ++ toString i) s) := by
  induction fields generalizing s with
  | nil => exact p
  | cons i xs ih => exact ih (field p i)

/-- A property of generated C names closed under the lvalue
    constructors holds for every physical slot. -/
theorem generated (e : Emitter) (i : Nat) {P : String → Prop}
    (name : ∀ stem ∈ ["place","a","s"], ∀ n, P (e.slotName stem n))
    (indirect : ∀ n, P ("(*" ++ e.slotName "a" n ++ ")"))
    (field : ∀ {s}, P s → ∀ n : Nat, P (s ++ ".f" ++ toString n))
    (group : ∀ {s}, P s → P ("(" ++ s ++ ")")) : P (e.place i) := by
  have grouped (n j : Nat) : P ("((*" ++ e.slotName "a" n ++ ").f" ++ toString j ++ ")") := by
    simpa [String.append_assoc] using group (field (indirect n) j)
  unfold Emitter.place
  dsimp only
  split <;> first | apply recordFields _ _ field | (split <;> first | apply grouped | skip)
  all_goals
    split
    · exact name "place" (by simp) _
    split
    · exact name "a" (by simp) _
    split
    · apply indirect
    · exact name "s" (by simp) _

theorem place (e : Emitter) (i : Nat) : Place (e.place i) := by
  have roots (stem : String) (allowed : stem ∈ ["place","a","s"]) (j : Nat) : Name (e.slotName stem j) := by
    apply slot
    simp at allowed
    rcases allowed with rfl|rfl|rfl <;> simp [Name,Subsequent,Initial,String.toList] <;> decide
  exact generated e i (fun st h n => .name (roots st h n))
    (fun n => .deref (roots "a" (by simp) n)) Place.field Place.group

def SingleLine (s : String) := '\n' ∉ s.toList

theorem SingleLine.append (x : SingleLine s) (y : SingleLine t) : SingleLine (s ++ t) := by
  exact fun hit => (List.mem_append.mp hit).elim x y

theorem digits_single (n : Nat) : SingleLine (toString n) := by
  intro h
  have := decimal n '\n' h
  exact (by unfold Subsequent Initial; decide : ¬ Subsequent '\n' false) this

private theorem of_name (n : Name name) : SingleLine name := by
  unfold Name at n
  unfold SingleLine
  cases eq : name.toList with
  | nil => simp
  | cons first tail =>
    rw [eq] at n
    intro found
    have bad : ¬ Subsequent '\n' false := by unfold Subsequent Initial; decide
    rcases List.mem_cons.mp found with rfl|h
    · exact bad (.inl n.1)
    · exact bad (n.2 _ h)

theorem Place.single (h : Place s) : SingleLine s := by
  induction h with
  | name n => exact of_name n
  | deref n => exact ((SingleLine.append (by unfold SingleLine; decide) (of_name n)).append (by unfold SingleLine; decide))
  | field _ i ih => exact (ih.append (by unfold SingleLine; decide)).append (digits_single i)
  | group _ ih => exact ((SingleLine.append (by unfold SingleLine; decide) ih).append (by unfold SingleLine; decide))

end ViveProofs.Renderer.Places
