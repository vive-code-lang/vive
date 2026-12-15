-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Text.Scan
import ViveProofs.Text.Trim
import ViveProofs.Text.Split

namespace ViveProofs.Text

theorem Suffix.scalarAt (h : Suffix s i (c :: cs)) : Vive.Text.scalarAt s i = c := by
  unfold Vive.Text.scalarAt
  split <;> exact h.char

theorem Suffix.scan (h : Suffix s i cs) :
    Vive.Text.scan s p i = i + width (cs.takeWhile p) := by
  have full : Suffix s i (cs ++ []) := by simpa
  simp only [Vive.Text.scan,String.endPos,h.size,full.takeWhile_pos]

theorem Suffix.scan_all (h : Suffix s i cs) :
    Vive.Text.scan s p i = s.utf8ByteSize ↔ ∀ c ∈ cs, p c = true := by
  rw [h.scan,h.size,Nat.add_left_cancel_iff]
  clear h
  induction cs with
  | nil => simp
  | cons c cs ih =>
    by_cases hit : p c
    · simp [hit,ih]
    · have := c.utf8Size_pos
      simp [hit]; omega

theorem scan_contains (s : String) (c : Char) :
    (Vive.Text.scan s (· != c) != s.utf8ByteSize) = s.contains c := by
  rw [Bool.eq_iff_iff,bne_iff_ne,ne_eq,(Suffix.start s).scan_all,contains_iff]
  simp

theorem scan_either (s : String) (a b : Char) :
    (Vive.Text.scan s (fun c => c != a && c != b) != s.utf8ByteSize) =
      (s.contains a || s.contains b) := by
  rw [Bool.eq_iff_iff,bne_iff_ne,ne_eq,(Suffix.start s).scan_all,Bool.or_eq_true,
    contains_iff,contains_iff]
  simp only [Bool.and_eq_true,bne_iff_ne,forall_and]
  by_cases hit : a ∈ s.toList
  · exact iff_of_true (fun h => h.1 a hit rfl) (.inl hit)
  by_cases other : b ∈ s.toList
  · exact iff_of_true (fun h => h.2 b other rfl) (.inr other)
  exact iff_of_false (fun h => h ⟨fun _ mem eq => hit (eq ▸ mem),
    fun _ mem eq => other (eq ▸ mem)⟩) (fun either => either.elim hit other)

theorem before_eq (s : String) (delimiter : Char) : Vive.Text.before s delimiter = s.takeWhile (· != delimiter) := rfl

theorem Suffix.scan_before (h : Suffix s i (xs ++ sep :: ys)) (plain : sep ∉ xs) :
    Vive.Text.scan s (· != sep) i = i + width xs := by
  rw [h.scan,List.takeWhile_append_of_pos (Delimited.accepted plain)]
  simp

theorem first_none (s : String) (sep : Char) :
    Vive.Text.splitFirst? s sep = none ↔ sep ∉ s.toList := by
  simp only [Vive.Text.splitFirst?,←contains_iff,←scan_contains,beq_iff_eq,bne_iff_ne]
  split <;> simp_all

/-- The suffix starts after the whole scalar and can contain more separators. -/
theorem first_some {s a b : String} (sep : Char) :
    Vive.Text.splitFirst? s sep = some (a,b) ↔ s.toList = a.toList ++ sep :: b.toList ∧ sep ∉ a.toList := by
  have read (xs ys : List Char) (shape : s.toList = xs ++ sep :: ys) (left : sep ∉ xs) :
      Vive.Text.splitFirst? s sep = some (String.mk xs,String.mk ys) := by
    have pos : Suffix s 0 (xs ++ sep :: ys) := shape ▸ Suffix.start s
    rw [Vive.Text.splitFirst?,pos.scan_before left,if_neg (mt eq_of_beq (Nat.ne_of_lt pos.advance.inside))]
    exact congrArg some (Prod.ext pos.extract pos.advance.tail.extract_rest)
  constructor
  · intro found
    rcases Delimited.partition s.toList sep with no | ⟨xs,ys,left,shape⟩
    · rw [(first_none s sep).mpr no] at found; contradiction
    · rw [read xs ys shape left] at found
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj found)
      exact ⟨shape,left⟩
  · rintro ⟨shape,left⟩
    exact read _ _ shape left

theorem first_pair (s : String) (sep : Char) :
    s.splitOn (String.singleton sep) = [a,b] ↔ Vive.Text.splitFirst? s sep = some (a,b) ∧ ¬ b.contains sep := by
  rw [splitOn_two,first_some,contains_iff,and_assoc]

/-- A complete field has at most one suffix. A projection keeps the first two spellings. -/
theorem field_eq (s : String) (sep : Char) (complete : Bool) : Vive.Text.splitField? s sep complete =
    match s.splitOn (String.singleton sep) with
    | [] => none
    | name :: args => if complete && !args.tail.isEmpty then none else some (name,args.head?) := by
  obtain ⟨chars⟩ := s
  obtain ⟨fields,parts⟩ := Delimited.total chars sep
  rw [(splitOn_iff _ _).mpr parts]
  unfold Vive.Text.splitField?
  cases parts with
  | last clean => simp [(first_none _ sep).mpr clean]
  | @more key typ tail clean more =>
    have ann : Vive.Text.splitFirst? ⟨key ++ sep :: typ⟩ sep = some (⟨key⟩,⟨typ⟩) :=
      (first_some sep).mpr ⟨rfl,clean⟩
    rw [ann]
    simp only [Vive.Text.before,takeWhile,String.toList,←more.initial]
    cases more with
    | last clean => cases complete <;> simp [contains_iff,clean,List.head!]
    | @more val extra rest clean later =>
      match rest with
      | [] => exact (later.nonempty rfl).elim
      | _ :: _ => cases complete <;> simp [contains_iff,List.head!]

theorem field_iff (s : String) (sep : Char) (suffix : Option String) :
    Vive.Text.splitField? s sep = some (name,suffix) ↔ Delimited sep s.toList (name :: suffix.toList) := by
  rw [field_eq,←splitOn_iff]
  generalize s.splitOn (String.singleton sep) = fields
  match fields with
  | [] | [_] | [_,_] | _::_::_::_ => cases suffix <;> simp [Option.toList]

theorem hasPair_iff (s : String) (mark : Char) :
    Vive.Text.hasPair s mark ↔ [mark,mark] <:+: s.data := by
  have aux {i cs} (h : Suffix s i cs) :
      Vive.Text.findPair s mark i ≠ s.utf8ByteSize ↔ [mark,mark] <:+: cs := by
    induction cs generalizing i with
    | nil => rw [Vive.Text.findPair,h.scan]; simp [h.empty]; omega
    | cons c cs ih =>
      rw [List.infix_cons_iff]
      by_cases eq : c = mark
      · subst c
        have stop : Vive.Text.scan s (· != mark) i = i := by rw [h.scan]; simp
        rw [Vive.Text.findPair,stop]
        cases cs with
        | nil => simp [h.tail.empty]
        | cons d ds =>
          rw [if_pos h.tail.inside,h.tail.char]
          by_cases e : d = mark
          · simp [e,Nat.ne_of_lt h.inside]
          · simpa [e,Ne.symm e] using ih h.tail
      · have same : Vive.Text.scan s (· != mark) i = Vive.Text.scan s (· != mark) (i+c.utf8Size) := by
          rw [h.scan,h.tail.scan]
          simp [eq,Nat.add_assoc]
        rw [Vive.Text.findPair,same,←Vive.Text.findPair]
        simpa [Ne.symm eq] using ih h.tail
  rw [Vive.Text.hasPair,bne_iff_ne]
  exact aux (Suffix.start s)

end ViveProofs.Text
