-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Ascii

/-! A maximal spelling consumes the longest prefix in the specified
    lexical class. Length here counts Unicode scalars. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text

abbrev Spelling := List Char → Prop

structure Longest (form : Spelling) (source token rest : List Char) : Prop where
  split : source = token ++ rest
  valid : form token
  longest : ∀ candidate more, source = candidate ++ more → form candidate → candidate.length ≤ token.length

def Missing (form : Spelling) (source : List Char) :=
  ∀ token rest, source = token ++ rest → ¬form token

theorem Longest.unique (h : Longest form source token rest) (g : Longest form source other tail) :
    token = other ∧ rest = tail :=
  List.append_inj (h.split.symm.trans g.split)
    (Nat.le_antisymm (g.longest _ _ h.split h.valid) (h.longest _ _ g.split g.valid))

theorem Longest.exists (h : Longest form source token rest) : ¬Missing form source :=
  fun no => no _ _ h.split h.valid

theorem Longest.empty (h : form []) : Longest form [] [] [] := by
  refine ⟨rfl, h, ?_⟩
  rintro (_ | ⟨_, _⟩) _ eq _
  · exact Nat.le_refl 0
  · cases eq

theorem Longest.stop (nil : form []) (stop : ∀ w r, cs = w ++ r → ¬form (c :: w)) :
    Longest form (c :: cs) [] (c :: cs) := by
  refine ⟨rfl, nil, ?_⟩
  rintro (_ | ⟨_, w⟩) _ eq h
  · exact Nat.le_refl 0
  · obtain ⟨rfl, remainder⟩ := List.cons.inj eq
    exact (stop w _ remainder h).elim

theorem Longest.prepend (h : Longest form src token rest) (accept : next (c :: token))
    (peel : ∀ w r, src = w ++ r → next (c :: w) → form w) :
    Longest next (c :: src) (c :: token) rest := by
  refine ⟨by rw [h.split]; rfl, accept, ?_⟩
  rintro (_ | ⟨_, w⟩) more eq valid
  · exact Nat.zero_le _
  · obtain ⟨rfl, tail⟩ := List.cons.inj eq
    exact Nat.succ_le_succ (h.longest _ _ tail (peel w more tail valid))

theorem Longest.prependTwo (h : Longest form src token rest) (accept : next (a :: b :: token))
    (peel : ∀ w, next (a :: b :: w) → form w) :
    Longest next (a :: b :: src) (a :: b :: token) rest := by
  apply Longest.prepend (form := fun w => next (a :: w)) _ accept (by intros; assumption)
  exact h.prepend accept (fun w _ _ => peel w)

theorem Missing.prepend (h : Missing form src) (nil : ¬next [])
    (peel : ∀ w r, src = w ++ r → next (c :: w) → form w) :
    Missing next (c :: src) := by
  rintro (_ | ⟨_, w⟩) more eq valid
  · exact nil valid
  · obtain ⟨rfl, tail⟩ := List.cons.inj eq
    exact h _ _ tail (peel w more tail valid)

/-- Any such character advances one byte and one column on its line. -/
def Plain (c : Char) := Ascii c ∧ c ≠ '\n'

instance (c : Char) : Decidable (Plain c) := by unfold Plain; infer_instance

theorem initial_plain (h : Lexical.Initial c) : Plain c := by
  refine ⟨initial_ascii h, ?_⟩
  rintro rfl
  have no : ¬Lexical.Initial '\n' := by unfold Lexical.Initial; decide
  exact no h

theorem Digit.plain (h : Digit pre c) : Plain c := by
  refine ⟨h.ascii, ?_⟩
  rintro rfl
  have no : ¬Digit pre '\n' := by rcases pre with _ | (_ | _) <;> decide
  exact no h

def Run (p : Char → Prop) (chars : List Char) : Prop := ∀ c ∈ chars, p c

theorem Run.prepend (h : Longest (Run p) src token rest) (head : p c) :
    Longest (Run p) (c :: src) (c :: token) rest :=
  h.prepend (List.forall_mem_cons.mpr ⟨head, h.valid⟩) (fun _ _ _ v => (List.forall_mem_cons.mp v).2)

theorem Run.stop (head : ¬p c) : Longest (Run p) (c :: cs) [] (c :: cs) :=
  Longest.stop (by simp [Run]) (fun _ _ _ v => head (List.forall_mem_cons.mp v).1)

theorem Run.ascii_width (h : Run Ascii chars) : width chars = chars.length := by
  induction chars with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨small, rest⟩ := List.forall_mem_cons.mp h
    simp [small.size, ih rest, Nat.add_comm]

/-- The production word reader returns the spelling and the byte after it. -/
def Recognized (form : Spelling) (source : List Char) (got : Vive.Surface.Lexer.Offset pos × String) :=
  ∃ token rest, Longest form source token rest ∧ got.1.val = pos + width token ∧ got.2 = String.mk token

theorem Longest.recognized {stop : Vive.Surface.Lexer.Offset pos} (longest : Longest form source token rest) (h : Suffix s pos source)
    (bound : stop.val = pos + width token) :
    Recognized form source (stop, s.extract ⟨pos⟩ ⟨stop.val⟩) := by
  refine ⟨token, rest, longest, bound, ?_⟩
  simp only [bound]
  rw [longest.split] at h
  exact h.extract

end ViveProofs.Grammar.Lexer
