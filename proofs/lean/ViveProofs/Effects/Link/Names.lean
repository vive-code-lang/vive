-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Persistence.Names
import ViveProofs.Effects.Symbols

namespace ViveProofs.Effects.Symbols
open Vive.Surface
open Inference.Persistence (Plain)

def Simple (name : String) := Plain name ∧ '.' ∉ name.toList

theorem lexical (valid : Grammar.Lexical.Name s h) : Simple s := by
  refine ⟨Inference.Persistence.plain_of_lexical valid,?_⟩
  have bad : ¬Grammar.Lexical.Subsequent '.' h := by
    unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial
    cases h <;> decide
  unfold Grammar.Lexical.Name at valid
  cases eq : s.toList <;> rw [eq] at valid
  · contradiction
  · simp only [List.mem_cons,not_or]
    exact ⟨fun eq => bad (.inl (eq.symm ▸ valid.1)),fun mem => bad (valid.2 _ mem)⟩

theorem simple (valid : validName s) : Simple s :=
  lexical ((Grammar.Lexical.name_iff s).mp (Bool.and_eq_true_iff.mp valid).1)

theorem avoids (s : String) (c : Char) : s.contains c = false ↔ c ∉ s.toList := by
  have start : Text.Suffix s (0 : String.Pos).byteIdx s.toList := Text.Suffix.start s
  have fact := start.all (fun x => x != c)
  simp only [bne,Bool.not_not,bne_iff_ne,beq_iff_eq] at fact
  rw [String.contains,String.any,fact]
  simp
  exact ⟨fun h mem => h c mem rfl,fun h _ mem eq => h (eq ▸ mem)⟩

private theorem segment {as bs : List Char} (xs ys : List Char) (a : '.' ∉ xs) (b : '.' ∉ ys)
    (eq : xs ++ '.'::as = ys ++ '.'::bs) : xs = ys ∧ as = bs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,(List.cons.inj eq).2⟩
    | cons y ys => exact (b (List.mem_cons.mpr (.inl (List.cons.inj eq).1))).elim
  | cons x xs ih =>
    cases ys with
    | nil => exact (a (by simp [(List.cons.inj eq).1])).elim
    | cons y ys =>
      obtain ⟨rfl,next⟩ := List.cons.inj eq
      obtain ⟨rfl,same⟩ := ih ys (fun h => a (.tail _ h)) (fun h => b (.tail _ h)) next
      exact ⟨rfl,same⟩

private theorem separated {x y a b : String} (ha : '.' ∉ a.toList) (hb : '.' ∉ b.toList)
    (eq : x ++ "." ++ a = y ++ "." ++ b) : x = y ∧ a = b := by
  have both := congrArg (fun s : String => s.toList.reverse) eq
  have rev : a.toList.reverse ++ '.'::x.toList.reverse = b.toList.reverse ++ '.'::y.toList.reverse := by
    simpa using both
  obtain ⟨name,owner⟩ := segment _ _ (by simpa using ha) (by simpa using hb) rev
  exact ⟨congrArg String.mk (List.reverse_inj.mp owner),congrArg String.mk (List.reverse_inj.mp name)⟩

private theorem plain_canonical (root owner : String) (p : Plain owner) (s : Simple name) :
    Plain (canonical root owner name) := by
  have n := (avoids name '.').mpr s.2
  simp only [canonical,Resolve.Names.canonical,n,Bool.false_eq_true,↓reduceIte]
  split
  · simp [Plain]
    exact ⟨p,s.1⟩
  · exact s.1

/-- An ordinary identifier splits from its module at the final dot.
    Encoded member names begin with the reserved dollar marker. -/
theorem unique {root owner : String} (p : Plain owner) (s : Simple name)
    (eq : canonical root mod candidate = canonical root owner name) : mod = owner ∧ candidate = name := by
  have plain : Plain (canonical root mod candidate) := eq.symm ▸ plain_canonical root owner p s
  have cand : candidate.contains '.' = false := by
    by_cases h : candidate.contains '.'
    · simp [Plain,canonical,Resolve.Names.canonical,h] at plain
    · simpa using h
  have no := (avoids _ _).mp cand
  simp only [canonical,Resolve.Names.canonical,cand,(avoids _ _).mpr s.2,Bool.false_eq_true,↓reduceIte] at eq
  have dotted (x y : String) : '.' ∈ (x ++ "." ++ y).toList := by simp
  by_cases h : mod = root <;> by_cases k : owner = root <;> simp [h,k] at eq
  · exact ⟨h.trans k.symm,eq⟩
  · exact (no (eq.symm ▸ dotted _ _)).elim
  · exact (s.2 (eq ▸ dotted _ _)).elim
  · exact separated no s.2 eq

end ViveProofs.Effects.Symbols
