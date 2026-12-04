-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Replace.Match
import ViveProofs.Text.Replace.Relation

/-! The UTF-8 replacement loop implements greedy substitution of
    scalar sequences at aligned positions. -/
namespace ViveProofs.Text

private theorem add (s : String) (i : Nat) : (⟨i⟩ : String.Pos) + s = ⟨i + width s.toList⟩ := rfl

private theorem chars (x y : String) : (x ++ y).data = x.data ++ y.data := rfl

private theorem remainder (h : Suffix s b xs) : s.extract ⟨b⟩ s.endPos = String.mk xs := by
  have end_ : s.endPos = ⟨b + width xs⟩ := String.Pos.ext h.size
  rw [end_]
  apply Suffix.extract (ys := [])
  simpa

private theorem loop (xs before : List Char) (h : Suffix s b (before ++ xs)) (pat rep : String)
    (pos : 0 < pat.endPos.byteIdx) (ne : pat.toList ≠ []) (acc : String) :
    ∃ out, Replaces pat.toList rep.toList xs out ∧
      (String.replace.loop s pat rep pos acc ⟨b⟩ ⟨b+width before⟩).data = acc.data ++ before ++ out := by
  generalize len : xs.length = k
  induction k using Nat.strongRecOn generalizing xs before b acc
  rename_i k ih
  have cur := h.advance
  rw [String.replace.loop.eq_1]
  by_cases short : b+width before+pat.endPos.byteIdx > s.endPos.byteIdx
  · rw [dif_pos short,remainder h]
    refine ⟨xs,Replaces.short ?_,by simp [chars]⟩
    have size := cur.size
    change b+width before+width pat.toList > s.utf8ByteSize at short
    omega
  · rw [dif_neg short]
    dsimp only
    by_cases found : ∃ rest, xs = pat.toList ++ rest
    · have hit := (cur.substrEq pat).mpr found
      simp only [hit,ite_true,h.extract,add]
      obtain ⟨rest,rfl⟩ := found
      have next := cur.advance
      have sub : rest.length < k := by
        have nz : pat.toList.length ≠ 0 := fun e => ne (List.length_eq_zero_iff.mp e)
        rw [List.length_append] at len
        omega
      obtain ⟨ys,read,ok⟩ := ih _ sub rest [] (show Suffix s _ ([] ++ rest) from next) (acc ++ String.mk before ++ rep) rfl
      exact ⟨_,.hit ne read,by simpa [chars] using ok⟩
    · have miss := mt (cur.substrEq pat).mp found
      rw [if_neg miss]
      cases xs with
      | nil =>
        have size := cur.empty
        change ¬ b+width before+pat.endPos.byteIdx > s.utf8ByteSize at short
        omega
      | cons x xs =>
        rw [String.next,cur.char,shift_pos]
        have next : Suffix s b ((before ++ [x]) ++ xs) := by simpa using h
        have sub : xs.length < k := by rw [List.length_cons] at len; omega
        obtain ⟨ys,read,ok⟩ := ih _ sub xs (before ++ [x]) next acc rfl
        refine ⟨x::ys,.skip (fun r e => found ⟨r,e⟩) read,?_⟩
        simpa [Nat.add_assoc] using ok

theorem replacement (src pat rep : String) (ne : pat.toList ≠ []) :
    Replaces pat.toList rep.toList src.toList (src.replace pat rep).toList := by
  have pos : 0 < pat.endPos.byteIdx := width_pos ne
  obtain ⟨out,relation,e⟩ := loop src.data [] (Suffix.start src) pat rep pos ne ""
  have same : (src.replace pat rep).toList = out := by
    rw [String.replace,dif_neg (Nat.ne_of_gt pos)]
    simpa using e
  rw [same]; exact relation

theorem replacement_iff (ne : pat.toList ≠ []) :
    (src : String).replace pat rep = out ↔ Replaces pat.toList rep.toList src.toList out.toList := by
  have r := replacement src pat rep ne
  exact ⟨fun e => e ▸ r,fun val => String.ext (r.same val rfl)⟩

end ViveProofs.Text
