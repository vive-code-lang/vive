-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Classes
import ViveProofs.Parser.Family.Grammar.Cell

/-! Ordered parameter names, including the optional parameter list of
    a named declaration or fragment. -/
namespace ViveProofs.Parser.Family
open Grammar.Rule (seq ref literal many optional)

namespace Form

private theorem binderShape (h : Binder false s key t) :
    Syntax g braced s t ∨ (Vive.Surface.validName (token s).text ∧ advance s = t) := by
  rw [←h.2.2]
  have ok := h.1
  unfold binderEnd
  split
  next mark =>
    simp only [mark,↓reduceIte] at ok
    have name_ : Syntax g ident (advance s) (advance (advance s)) :=
      Syntax.ident ok.1
    exact .inl ((Syntax.literal mark).seq (name_.seq (Syntax.literal ok.2)))
  next no =>
    simp [no] at ok
    exact .inr ⟨ok,rfl⟩

private theorem first (valid : Schema g) (h : Binder false s key t) :
    Syntax g parameter s t := by
  rcases binderShape (g:=g) h with enclosed | ⟨ok,rfl⟩
  · exact enclosed.grant (valid.forms _ braced (by simp [named]))
  · exact (Syntax.ident ok).grant (valid.forms _ ident (by simp [named]))

private theorem list {P : Reading α} (render : ∀ {s x t}, P s x t → Syntax g rule s t)
    (h : Series P (Probe true ",") s xs t) :
    ∃ u, Syntax g rule s u ∧ Syntax g (many (seq (literal ",") rule)) u t := by
  induction h with
  | last one end_ =>
    unfold Probe at end_
    split at end_
    · cases end_.1
    · rw [←end_.2]; exact ⟨_,render one,.none⟩
  | next one more _ ih =>
    unfold Probe at more
    split at more
    next mark =>
      obtain ⟨_,rfl⟩ := more
      simp only [Bool.true_and,beq_iff_eq] at mark
      obtain ⟨u,name_,tail⟩ := ih
      exact ⟨_,render one,((Syntax.literal mark).seq name_).more tail⟩
    next => cases more.1

theorem local_names (valid : Schema g) (h : Declared.LocalNames s ns t) :
    ∃ u, Syntax g parameter s u ∧ Syntax g (many (seq (optional (literal ",")) parameter)) u t := by
  induction h with
  | last one stop =>
    rw [←stop.2]
    exact ⟨_,first valid one,.none⟩
  | next one more _ ih =>
    obtain ⟨_,_,p⟩ := more
    obtain ⟨_,next,tail⟩ := ih
    refine ⟨_,first valid one,(Syntax.seq ?_ next).more tail⟩
    unfold Probe at p
    split at p <;> rw [←p.2]
    · rename_i comma
      exact (Syntax.literal (beq_iff_eq.mp (Bool.and_eq_true_iff.mp comma).2)).present
    · exact .absent

theorem formals (valid : Schema g) (h : Series (Binder false) (Probe true ",") s ns t) :
    Syntax g (ref "family-names") s t := by
  obtain ⟨_,start_,tail⟩ := list (first valid) h
  exact (start_.seq tail).grant (valid.forms _ names (by simp [named]))

private theorem keySyntax (valid : Schema g) (h : Declared.Key m s key t) :
    Syntax g templateKey s t := by
  unfold Declared.Key at h
  split at h
  · rw [←h.2.2]
    have name_ : Syntax g (.token "CORE-NAME") s (advance s) :=
      Syntax.lexical ((Grammar.Lexical.core_name_iff _).mpr (Grammar.Lexical.physical_member h.1))
    exact name_.grant (valid.forms _ _ (by simp [named]))
  · rcases binderShape (g:=g) h with enclosed | ⟨ok,rfl⟩
    · exact enclosed.grant (valid.forms _ braced (by simp [named]))
    · have name_ := (Grammar.Lexical.name_iff _ _).mp (Bool.and_eq_true_iff.mp ok).1
      have physical : Syntax g (.token "CORE-NAME") s (advance s) :=
        Syntax.lexical ((Grammar.Lexical.core_name_iff _).mpr (.inl (Grammar.Lexer.name_hyphen name_)))
      exact physical.grant (valid.forms _ _ (by simp [named]))

private theorem modifier (h : Declared.Mode k s m t) :
    Syntax g (optional mode) s t ∨ (Syntax g (literal "syntax") s t ∧ m = some .text) := by
  unfold Declared.Mode at h
  split at h
  · rw [←h.2,h.1]
    unfold Vive.Surface.Frame.DeclarationFamily.mode?
    split
    · exact .inr ⟨Syntax.literal (by assumption),rfl⟩
    · exact .inl (Syntax.literal (by assumption)).left.present
    · exact .inl (Syntax.literal (by assumption)).right.present
    · exact .inl .absent
  · rw [←h.2]; exact .inl .absent

private theorem marked (valid : Schema g) (h : Declared.Formal kind s f t) :
    Syntax g formal s t := by
  obtain ⟨m,p,u,w,chosen,n,tag,tail⟩ := h
  have start_ := keySyntax valid n
  have typed : Syntax g parameterForm s w := by
    unfold Declared.Input at tag
    split at tag
    next capture =>
      obtain ⟨_,read,_⟩ := tag
      have absent : m = none := by cases m <;> simp_all
      have same : s = p := by
        unfold Declared.Mode at chosen
        split at chosen
        · simpa [←chosen.1,absent] using chosen.2
        · exact chosen.2
      rw [same]
      exact (start_.seq ((Syntax.literal capture.2).seq (inputRun valid read.progress.1 read.progress.2))).right.right
    next =>
      cases tag.2
      rcases modifier (g:=g) chosen with mode | ⟨written,rfl⟩
      · exact (mode.seq start_).left.right
      · exact (written.seq (first valid (by simpa [Declared.Key,Vive.Surface.Frame.DeclarationFamily.placeBinder] using n))).left
  have suffix_ : Syntax g (optional fallback) w t := by
    unfold Declared.Fallback at tail
    split at tail
    next mark =>
      obtain ⟨_,read,_⟩ := tail
      exact ((Syntax.literal mark).seq (textual valid read)).present
    next =>
      cases tail.2
      exact .absent
  exact (typed.seq suffix_).grant (valid.forms _ _ (by simp [named]))

theorem optional_names (valid : Schema g)
    (h : if (token s).text = ")" then ns = #[] ∧ advance s = t else Declared.Members kind true s ns t) :
    Syntax g (seq (optional (ref "template-names")) (literal ")")) s t := by
  split at h
  · rename_i close
    rw [←h.2]; exact Syntax.absent.seq (Syntax.literal close)
  · obtain ⟨_,_,u,items,mark,rfl⟩ := h
    obtain ⟨_,one,rest⟩ := list (marked valid) items
    have form_ : Syntax g (ref "template-names") s u :=
      (one.seq rest).grant (valid.forms _ _ (by simp [named,sequence]))
    exact form_.present.seq (Syntax.literal mark)

private theorem grouped (valid : Schema g)
    (h : Series (Binder false) (MoreNames false selecting) s xs t) :
    ∃ u, Syntax g parameter s u ∧ Syntax g (many parameter) u t := by
  induction h with
  | last one end_ =>
    rw [←end_.same]
    exact ⟨_,first valid one,.none⟩
  | next one more _ ih =>
    cases more.same
    obtain ⟨_,name_,rest⟩ := ih
    exact ⟨_,first valid one,name_.more rest⟩

theorem binder (valid : Schema g) (mark : Probe true "(" s tuple u)
    (ns : Parameters tuple u xs t false selecting) :
    Syntax g (ref "family-parameters") s t := by
  unfold Probe at mark
  split at mark
  next op =>
    obtain ⟨rfl,rfl⟩ := mark
    simp only [Bool.true_and,beq_iff_eq] at op
    obtain ⟨_,v,params,close,rfl⟩ := ns
    have p := (Syntax.literal op).seq ((formals valid params).seq (Syntax.literal close))
    exact p.grant (valid.forms _ (paren (ref "family-names")) (by simp [named]))
  next =>
    obtain ⟨rfl,rfl⟩ := mark
    obtain ⟨_,v,params,rfl⟩ := ns
    obtain ⟨_,one,rest⟩ := grouped valid params
    exact (one.seq rest).grant (valid.forms _ (adjacentItems parameter) (by simp [named]))


theorem selectionHead (valid : Schema g) (h : Head false s b t) :
    Syntax g (ref "family-parameters") s t := by
  obtain ⟨u,v,op,index,params,_⟩ := h
  unfold Ordinal at index
  split at index
  · cases index.2
    exact binder valid op params
  · rename_i yes
    have flat : b.tuple = false := by
      cases kind : b.tuple
      · rfl
      · simp [noOrdinal,kind] at yes
    rw [flat] at op params
    have same : s = u := by
      unfold Probe at op
      split at op
      · cases op.1
      · exact op.2
    cases same
    obtain ⟨_,_,idx,comma,_,rfl⟩ := index
    obtain ⟨_,_,values,rfl⟩ := params
    obtain ⟨_,one,rest⟩ := grouped valid values
    exact ((first valid idx).seq ((Syntax.literal comma).seq (one.seq rest))).grant
      (valid.forms _ indexedParameters (by simp [named]))

private theorem plainSeries (valid : Schema g)
    (h : Series (Declared.Formal kind) Declared.More s ns t) : Syntax g (many formal) s t := by
  induction h with
  | last item end_ => rw [←end_.2]; exact (marked valid item).more .none
  | next item more _ ih =>
    obtain ⟨_,rfl⟩ := more
    exact (marked valid item).more ih

theorem plain_names (valid : Schema g)
    (h : if Declared.more s then Declared.Members kind false s ns t else ns = #[] ∧ s = t) :
    Syntax g (many formal) s t := by
  split at h
  · obtain ⟨_,_,u,vs,rfl⟩ := h
    exact plainSeries valid vs
  · rw [←h.2]; exact .none

end Form

end ViveProofs.Parser.Family
