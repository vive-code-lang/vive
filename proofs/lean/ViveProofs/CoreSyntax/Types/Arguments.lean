-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeSyntax
import ViveProofs.Text.Scan

/-! In a list of type arguments, a comma at depth zero separates
    arguments. A comma inside angle brackets is part of its argument.
    Trimming each balanced fragment must leave a nonempty spelling. -/
namespace ViveProofs.CoreSyntax.Types
open Vive.Core.TypeExpr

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

private theorem trimmed : Trimmed chars val ↔ val = (String.mk chars).trim ∧ val.isEmpty = false := by
  rw [Text.trim,Text.filled]; rfl

/-- `before` contains the part of the current argument already scanned.
    A separating comma starts a new argument at depth zero. -/
inductive Parts : Nat → List Char → List Char → List String → Prop where
  | last (part : Part d xs) (value : Trimmed (before ++ xs) v) : Parts d before xs [v]
  | more (part : Part d xs) (value : Trimmed (before ++ xs) v) (tail : Parts 0 [] rest vs) :
      Parts d before (xs ++ ',' :: rest) (v :: vs)

abbrev Arguments := Parts 0 []

private theorem Parts.nil_iff :
    Parts d before [] names ↔ d = 0 ∧ ∃ v, Trimmed before v ∧ names = [v] := by
  constructor
  · intro h
    generalize hx : ([] : List Char) = xs at h
    cases h with
    | last part val =>
      cases hx
      cases part
      exact ⟨rfl, _, by simpa using val, rfl⟩
    | more _ _ _ => simp at hx
  · rintro ⟨rfl,v,h,rfl⟩; exact .last .stop (by simpa using h)

private theorem Parts.split (h : Parts d before xs names) (hx : xs = c :: cs) :
    (∃ e, Shift d c e ∧ Parts e (before ++ [c]) cs names) ∨
    (c = ',' ∧ d = 0 ∧ ∃ v vs, Trimmed before v ∧ Parts 0 [] cs vs ∧ names = v :: vs) := by
  cases h with
  | last part val =>
    cases hx
    cases part with
    | step s tail => exact .inl ⟨_,s,.last tail (by simpa using val)⟩
  | more part val rest =>
    cases part with
    | stop =>
      cases hx
      exact .inr ⟨rfl,rfl,_,_,by simpa using val,rest,rfl⟩
    | step s tail =>
      cases hx
      exact .inl ⟨_,s,.more tail (by simpa using val) rest⟩

private theorem Shift.unique (s : Shift d c e) (h : Shift d c k) : e = k := by
  cases s <;> cases h <;> simp_all

private theorem Parts.shift (s : Shift d c e) :
    Parts d before (c :: cs) names ↔ Parts e (before ++ [c]) cs names := by
  constructor
  · intro h
    rcases h.split rfl with ⟨_,other,next⟩ | ⟨rfl,rfl,_⟩
    · rwa [s.unique other]
    · cases s; contradiction
  · intro h
    cases h with
    | last part value => exact .last (.step s part) (by simpa using value)
    | more part value rest => exact .more (.step s part) (by simpa using value) rest

private theorem Parts.comma :
    Parts 0 before (',' :: cs) names ↔
    ∃ v vs, Trimmed before v ∧ Parts 0 [] cs vs ∧ names = v :: vs := by
  constructor
  · intro h
    rcases h.split rfl with ⟨_,s,_⟩ | ⟨_,_,zs⟩
    · cases s; contradiction
    · exact zs
  · rintro ⟨v,vs,val,tail,rfl⟩
    exact .more .stop (by simpa using val) tail

private theorem Parts.noClose : ¬ Parts 0 before ('>' :: cs) names := by
  intro h
  rcases h.split rfl with ⟨_,s,_⟩ | ⟨bad,_⟩
  · cases s; contradiction
  · contradiction

private theorem skip_step (h : Text.Suffix s i (c :: tail)) (lt : i < stop) :
    Substring.takeWhileAux s ⟨stop⟩ plain ⟨i⟩ =
      if plain c then Substring.takeWhileAux s ⟨stop⟩ plain ⟨i+c.utf8Size⟩ else ⟨i⟩ := by
  rw [Substring.takeWhileAux.eq_1,dif_pos (show (⟨i⟩ : String.Pos) < ⟨stop⟩ from lt),h.char]
  simp [String.next,h.char,String.Pos.addChar_eq]

private theorem Shift.advance (k : Shift d c e) (h : Text.Suffix s i (c :: tail)) (lt : i < stop) :
    arguments.scan s ⟨stop⟩ first ⟨i⟩ d args =
      arguments.scan s ⟨stop⟩ first ⟨i + c.utf8Size⟩ e args := by
  rw [arguments.scan.eq_1 s ⟨stop⟩ first ⟨i⟩,skip_step h lt]
  cases k
  case other =>
    rw [arguments.scan.eq_1 s ⟨stop⟩ first ⟨i+c.utf8Size⟩]
    simp_all [plain]
  all_goals simp_all [plain,h.scalarAt] <;> rfl

private theorem Shift.exists_next (cut : ¬(c = ',' ∧ d = 0)) (bad : ¬(c = '>' ∧ d = 0)) :
    ∃ e, Shift d c e := by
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
    · exact (bad ⟨rfl,rfl⟩).elim
    · exact ⟨_,.leave⟩
  exact ⟨_,.other comma left right⟩

/-- The three byte positions separate the current argument's beginning,
    the next unread character and the end of the argument list. -/
private theorem scan_iff (h : Text.Suffix s start (before ++ (xs ++ tail)))
    (pos : i = start + Text.width before) (limit : stop = i + Text.width xs) :
    arguments.scan s ⟨stop⟩ ⟨start⟩ ⟨i⟩ d args = .ok vals ↔
      ∃ names, Parts d before xs names ∧ vals = args.reverse ++ names := by
  induction xs generalizing args d before start i with
  | nil =>
    have end_ : ¬i < stop := by simp [limit]
    have value : s.extract ⟨start⟩ ⟨i⟩ = String.mk before := pos ▸ h.extract
    rw [arguments.scan.eq_1,Substring.takeWhileAux.eq_1,dif_neg (show ¬(⟨i⟩ : String.Pos) < ⟨stop⟩ from end_)]
    dsimp only
    rw [dif_neg end_,value]
    by_cases zero : d = 0 <;> cases full : (String.mk before).trim.isEmpty <;>
      simp [and_assoc,Parts.nil_iff,trimmed,zero,full,List.reverseAux_eq,pure,Except.pure,bind,Except.bind,throw,throwThe]
    exact eq_comm
  | cons c xs ih =>
    have inside : i < stop := by rw [limit,Text.width_cons]; have := c.utf8Size_pos; omega
    have cur : Text.Suffix s i (c :: (xs ++ tail)) := pos ▸ h.advance
    have end_ : stop = i + c.utf8Size + Text.width xs := by simp [limit,Nat.add_assoc]
    by_cases cut : c = ',' ∧ d = 0
    · obtain ⟨rfl,rfl⟩ := cut
      have value : s.extract ⟨start⟩ ⟨i⟩ = String.mk before := pos ▸ h.extract
      rw [arguments.scan.eq_1,skip_step cur inside,if_neg (by decide : ¬plain ',')]
      dsimp only
      rw [dif_pos inside,cur.scalarAt,value]
      have next := ih (before := []) (args := (String.mk before).trim :: args) (d := 0)
        cur.tail (by simp) end_
      simp only [show ','.utf8Size = 1 from rfl] at next
      cases full : (String.mk before).trim.isEmpty <;>
        simp [and_assoc,full,Parts.comma,trimmed,next,throw,List.append_assoc]
      constructor
      · rintro ⟨ns,h,r⟩; exact ⟨_,⟨ns,h,rfl⟩,r⟩
      · rintro ⟨_,⟨ns,h,rfl⟩,r⟩; exact ⟨ns,h,r⟩
    by_cases bad : c = '>' ∧ d = 0
    · obtain ⟨rfl,rfl⟩ := bad
      rw [arguments.scan.eq_1,skip_step cur inside,if_neg (by decide : ¬plain '>')]
      dsimp only
      rw [dif_pos inside,cur.scalarAt]
      simp [Parts.noClose,throw]
    obtain ⟨e,k⟩ := Shift.exists_next cut bad
    rw [k.advance cur inside]
    have before' : Text.Suffix s start ((before ++ [c]) ++ (xs ++ tail)) := by simpa using h
    have pos' : i + c.utf8Size = start + Text.width (before ++ [c]) := by simp [pos,Nat.add_assoc]
    rw [ih before' pos' end_]
    simp only [Parts.shift k]

/-- Only the characters between the two boundaries determine the arguments. -/
theorem arguments_span_iff (h : Text.Suffix s start (xs ++ tail)) :
    arguments s ⟨start⟩ ⟨start + Text.width xs⟩ = .ok args ↔ Arguments xs args := by
  unfold arguments
  rw [scan_iff (before := []) h (by simp) rfl]
  simp [Arguments]

theorem arguments_iff : arguments spelling = .ok args ↔ Arguments spelling.toList args := by
  have h : Text.Suffix spelling 0 (spelling.toList ++ []) := by simpa using Text.Suffix.start spelling
  simpa [String.endPos,Text.width] using arguments_span_iff (args := args) h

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
