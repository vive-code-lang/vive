-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Join

/-! Fields separated by a string of several scalars. Inserting the
    delimiter between the fields returned by String.splitOn recovers
    the original source, including incomplete or overlapping matches. -/
namespace ViveProofs.Text
namespace Pattern

private def probe (s sep : String) (b : Nat) (seen matched : List Char) (acc : List String) :=
  s.splitOnAux sep ⟨b⟩ ⟨b + width (seen ++ matched)⟩ ⟨width matched⟩ acc

private theorem suffix {s : String} (part : s.toList = matched ++ rest) : Suffix s (width matched) rest :=
  ⟨matched,congrArg String.mk part,rfl⟩

private theorem done (source : Suffix s b (seen ++ matched)) :
    probe s sep b seen matched acc = acc.reverse ++ [String.mk (seen ++ matched)] := by
  have end_ : s.atEnd ⟨b+width (seen++matched)⟩ := decide_eq_true (by rw [source.size]; exact Nat.le_refl _)
  have pick : Suffix s b ((seen++matched)++[]) := by simpa
  rw [probe,String.splitOnAux.eq_1,if_pos end_,pick.extract,List.reverse_cons]

private theorem step {sep : String} (source : Suffix s b ((seen ++ matched) ++ c :: xs))
    (part : sep.toList = matched ++ d :: ds) :
    probe s sep b seen matched acc =
      if c = d then
        if ds = [] then
          probe s sep (b+width (seen++matched)+c.utf8Size) [] [] (String.mk seen :: acc)
        else probe s sep b seen (matched++[c]) acc
      else s.splitOnAux sep ⟨b⟩ (s.next ⟨b+width seen⟩) 0 acc := by
  have input := source.advance
  have split_ := suffix part
  have here : ¬s.atEnd ⟨b+width (seen++matched)⟩ := fun h => Nat.not_le.mpr input.inside (of_decide_eq_true h)
  have back : (⟨b+width (seen++matched)⟩ : String.Pos)-⟨width matched⟩ = ⟨b+width seen⟩ := by
    apply congrArg String.Pos.mk; simp; omega
  rw [probe,String.splitOnAux.eq_1,if_neg here,input.char,split_.char]
  simp only [beq_iff_eq]
  by_cases same : c = d
  · subst d
    have eol : sep.atEnd ⟨width matched+c.utf8Size⟩ ↔ ds = [] := by
      cases ds with
      | nil => simp [String.atEnd,←split_.tail.empty]
      | cons _ _ => simp [String.atEnd,Nat.not_le.mpr split_.tail.inside]
    have earlier : (⟨b+width (seen++matched)+c.utf8Size⟩ : String.Pos) - ⟨width matched+c.utf8Size⟩ = ⟨b+width seen⟩ := by
      apply congrArg String.Pos.mk; simp; omega
    rw [if_pos rfl,if_pos rfl]
    simp only [String.next,input.char,split_.char,shift_pos,eol]
    split
    · have field : Suffix s b (seen ++ (matched ++ c::xs)) := by simpa using source
      rw [earlier,field.extract]
      rfl
    · simp [probe,Nat.add_assoc]
  · rw [if_neg same,if_neg same,back]

private theorem recover (s sep : String) (b : Nat) (seen matched remains raw : List Char) (acc : List String)
    (src : Suffix s b ((seen ++ matched) ++ raw)) (partition : sep.toList = matched ++ remains) (live : remains ≠ []) :
    ∃ fields, fields ≠ [] ∧ sep.intercalate fields = String.mk ((seen ++ matched) ++ raw) ∧
      probe s sep b seen matched acc = acc.reverse ++ fields := by
  have all : sep.toList ≠ [] := by rw [partition]; simp [live]
  cases raw with
  | nil =>
    rw [List.append_nil] at src ⊢
    exact ⟨_,by simp,rfl,done src⟩
  | cons c xs =>
    cases remains with
    | nil => contradiction
    | cons d ds =>
      rw [step src partition]
      by_cases hit : c = d
      · subst d
        rw [if_pos rfl]
        by_cases full : ds = []
        · subst ds
          rw [if_pos rfl]
          obtain ⟨fields,some_,joined,run⟩ := recover s sep _ [] [] sep.toList xs (String.mk seen :: acc)
            src.advance.tail rfl all
          refine ⟨String.mk seen :: fields,by simp,?_,by simpa using run⟩
          rw [intercalate_cons _ _ _ some_,joined]
          apply String.ext
          change (seen ++ sep.toList) ++ xs = _
          rw [partition]; simp
        · rw [if_neg full]
          obtain ⟨fields,some_,joined,run⟩ := recover s sep b seen (matched ++ [c]) ds xs acc
            (by simpa using src) (by simpa using partition) full
          exact ⟨fields,some_,by simpa using joined,run⟩
      · rw [if_neg hit]
        obtain ⟨x,rest,nonempty⟩ : ∃ x ys, matched ++ c :: xs = x :: ys := by
          cases matched <;> simp
        have field : Suffix s b (seen ++ x :: rest) := by simpa [nonempty] using src
        obtain ⟨fields,some_,joined,run⟩ := recover s sep b (seen ++ [x]) [] sep.toList rest acc
          (by simpa using field) rfl all
        refine ⟨fields,some_,by simpa [nonempty] using joined,?_⟩
        simpa [probe,String.next,field.advance.char,Nat.add_assoc] using run
termination_by (matched.length + raw.length,remains.length)
decreasing_by
  all_goals subst_vars; simp_wf
  · left; omega
  · apply Prod.Lex.right' <;> omega
  · have len := congrArg List.length nonempty
    simp only [List.length_cons,List.length_append] at len
    left; omega

theorem joined (s sep : String) : sep.intercalate (s.splitOn sep) = s := by
  unfold String.splitOn
  split
  · rfl
  next h =>
    have nonempty : sep.toList ≠ [] := by
      intro empty
      have eq : sep = "" := congrArg String.mk empty
      simp [eq] at h
    obtain ⟨fields,_,joined,run⟩ := recover s sep 0 [] [] sep.toList s.toList [] (Suffix.start s) rfl nonempty
    change sep.intercalate (probe s sep 0 [] [] []) = s
    rw [run]
    exact joined

theorem two {s sep : String} (h : s.splitOn sep = [a,b]) : s = a ++ sep ++ b := by
  rw [←joined s sep,h]
  rfl

end Pattern
end ViveProofs.Text
