-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeSyntax
import ViveProofs.Text.Trim

/-! In a list of type arguments, a comma at depth zero separates
    arguments. A comma inside angle brackets is part of its argument.
    Trimming each balanced fragment must leave a nonempty spelling. -/
namespace ViveProofs.CoreSyntax.Types
open Vive.Core.TypeExpr (scanArgs arguments)

inductive Shift : Nat → Char → Nat → Prop where
  | enter : Shift d '<' (d+1)
  | leave : Shift (d+1) '>' d
  | inside : Shift (d+1) ',' (d+1)
  | other (comma : c ≠ ',') (left : c ≠ '<') (right : c ≠ '>') : Shift d c d

/-- Consume exactly the rest of one argument, closing every bracket. -/
inductive Part : Nat → List Char → Prop where
  | stop : Part 0 []
  | step (s : Shift d c e) (tail : Part e xs) : Part d (c :: xs)

def Trimmed (raw : List Char) (value : String) := value = String.mk (Text.strip raw) ∧ value.toList ≠ []

private theorem trimmed (s : String) : Trimmed s.toList val ↔ val = s.trim ∧ val.isEmpty = false := by
  rw [Text.trim,Text.filled]; rfl

/-- The initial was already read into the current argument. The next
    comma starts a new fragment with its own balanced delimiters. -/
inductive Parts : Nat → List Char → List Char → List String → Prop where
  | last (part : Part d xs) (value : Trimmed (before ++ xs) v) : Parts d before xs [v]
  | more (part : Part d xs) (value : Trimmed (before ++ xs) v) (tail : Parts 0 [] rest vs) :
      Parts d before (xs ++ ',' :: rest) (v :: vs)

abbrev Arguments := Parts 0 []

private theorem Shift.advance (s : Shift d c e) :
    scanArgs args part d (c :: cs) = scanArgs args (part.push c) e cs := by
  cases s <;> simp_all [scanArgs]

private theorem Part.advance (h : Part d xs) (part : String) :
    scanArgs args part d (xs ++ rest) = scanArgs args (String.mk (part.toList ++ xs)) 0 rest := by
  induction h generalizing part with
  | stop => simp
  | step s _ ih =>
    rw [List.cons_append,s.advance,ih]
    simp [String.push,String.toList]

private theorem last_iff : scanArgs args part d [] = .ok vals ↔
    d = 0 ∧ part.trim.isEmpty = false ∧ vals = args.toList ++ [part.trim] := by
  by_cases depth : d = 0 <;> cases full : part.trim.isEmpty <;>
    simp [scanArgs,depth,full,pure,Except.pure,bind,Except.bind,throw,throwThe] <;> exact eq_comm

private theorem comma_iff : scanArgs args part 0 (',' :: cs) = .ok vals ↔
    part.trim.isEmpty = false ∧ scanArgs (args.push part.trim) "" 0 cs = .ok vals := by
  cases full : part.trim.isEmpty <;> simp [scanArgs,full,throw]

private theorem Parts.read (h : Parts d before cs names) (args : Array String) :
    scanArgs args (String.mk before) d cs = .ok (args.toList ++ names) := by
  induction h generalizing args with
  | @last d xs before val part value =>
    have eq := part.advance (args := args) (rest := []) (String.mk before)
    rw [List.append_nil] at eq
    rw [eq,last_iff]
    obtain ⟨rfl,ok⟩ := (trimmed (String.mk (before ++ xs))).mp value
    exact ⟨rfl,ok,rfl⟩
  | @more d xs before val rest vs part value _ ih =>
    rw [part.advance,comma_iff]
    obtain ⟨rfl,ok⟩ := (trimmed (String.mk (before ++ xs))).mp value
    refine ⟨ok,?_⟩
    simpa using ih (args.push (String.mk (before ++ xs)).trim)

private theorem Parts.back (s : Shift d c e) (h : Parts e before cs names) (prefix_ : before = initial ++ [c]) :
    Parts d initial (c :: cs) names := by
  cases h with
  | last p value => exact .last (.step s p) (by simpa [prefix_] using value)
  | more p value tail => exact .more (.step s p) (by simpa [prefix_] using value) tail

private theorem scan_sound (h : scanArgs args part d cs = .ok vals) :
    ∃ names, Parts d part.toList cs names ∧ vals = args.toList ++ names := by
  induction cs generalizing args part d with
  | nil =>
    obtain ⟨rfl,fill,eq⟩ := last_iff.mp h
    exact ⟨_,.last .stop (by simpa using (trimmed part).mpr ⟨rfl,fill⟩),eq⟩
  | cons c cs ih =>
    by_cases cut : c = ',' ∧ d = 0
    · obtain ⟨rfl,rfl⟩ := cut
      obtain ⟨full,tail⟩ := comma_iff.mp h
      obtain ⟨ts,ok,eq⟩ := ih tail
      refine ⟨part.trim :: ts,.more .stop (by simpa using (trimmed part).mpr ⟨rfl,full⟩) ok,?_⟩
      simpa using eq
    · have shift : ∃ e, Shift d c e := by
        by_cases comma : c = ','
        · subst c
          cases d
          · exact (cut ⟨rfl,rfl⟩).elim
          · exact ⟨_,.inside⟩
        by_cases left : c = '<'
        · subst c; exact ⟨_,.enter⟩
        by_cases right : c = '>'
        · subst c
          cases d
          · simp [scanArgs,throw] at h
          · exact ⟨_,.leave⟩
        exact ⟨_,.other comma left right⟩
      obtain ⟨_,s⟩ := shift
      rw [s.advance] at h
      obtain ⟨ts,ok,eq⟩ := ih h
      exact ⟨ts,ok.back s rfl,eq⟩

theorem arguments_iff : arguments spelling = .ok args ↔ Arguments spelling.toList args := by
  constructor
  · intro h
    obtain ⟨names,ok,rfl⟩ := scan_sound h
    exact ok
  · intro h
    exact h.read #[]

theorem Parts.nonempty (h : Parts d before cs vals) : vals ≠ [] := by cases h <;> simp

theorem Trimmed.bound (h : Trimmed raw val) : val.length ≤ raw.length := by
  rw [h.1]; exact Text.strip_length raw

theorem Parts.bound (h : Parts d before cs vals) (m : v ∈ vals) : v.length ≤ before.length + cs.length := by
  induction h with
  | last _ val =>
    rcases List.mem_singleton.mp m with rfl
    simpa using val.bound
  | more _ val _ ih =>
    simp only [List.length_append,List.length_cons]
    rcases List.mem_cons.mp m with rfl | rest
    · have e := val.bound
      simp only [List.length_append] at e
      omega
    · have e := ih rest
      simp only [List.length_nil] at e
      omega

end ViveProofs.CoreSyntax.Types
