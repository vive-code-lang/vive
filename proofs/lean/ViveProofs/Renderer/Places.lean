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
  have digits : Wire.Numeral n (toString n).toList := (Wire.decimal_iff (.ofNat n) _).mpr rfl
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

theorem slot (e : Emitter) (i : Nat) (h : Name stem) : Name (e.slotName stem i) := by
  have base := affix h (decimal i)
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

private theorem recordFields (fields : List Nat) (p : Place s) :
    Place (fields.foldl (fun s i => s ++ ".f" ++ toString i) s) := by
  induction fields generalizing s with
  | nil => exact p
  | cons i xs ih => exact ih (.field p i)

theorem place (e : Emitter) (i : Nat) : Place (e.place i) := by
  have name (n : Nat) : Name (e.slotName "a" n) :=
    slot e n (by simp [Name,Subsequent,Initial,String.toList] <;> decide)
  have grouped (n i : Nat) : Place ("((*" ++ e.slotName "a" n ++ ").f" ++ toString i ++ ")") := by
    simpa [String.append_assoc] using Place.group (.field (.deref (name n)) i)
  unfold Emitter.place
  dsimp only
  split <;> first | apply recordFields | (split <;> first | apply grouped | skip)
  all_goals
    split
    · exact .name (slot e _ (by simp [Name,Subsequent,Initial,String.toList] <;> decide))
    split
    · exact .name (name _)
    split
    · exact .deref (name _)
    · exact .name (slot e _ (by simp [Name,Subsequent,Initial,String.toList] <;> decide))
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
