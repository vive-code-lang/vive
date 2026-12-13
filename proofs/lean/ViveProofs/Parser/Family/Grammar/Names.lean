-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Cell

/-! Ordered parameter names, including the optional parameter list of
    a named declaration or fragment. -/
namespace ViveProofs.Parser.Family
open Grammar.Rule (seq ref literal many optional)

namespace Form

private theorem first (valid : Schema g) (plain : PlainNames s) (h : Binder false s key t) :
    Syntax g parameter s t := by
  rw [←h.2.2]
  have ok := h.1
  unfold binderEnd
  split
  next mark =>
    simp only [mark,↓reduceIte] at ok
    have name_ : Syntax g ident (advance s) (advance (advance s)) :=
      Syntax.ident (plain.advance _ ok.1)
    exact ((Syntax.literal mark).seq (name_.seq (Syntax.literal ok.2))).grant
      (valid.forms _ braced (by simp [named]))
  next no =>
    simp [no] at ok
    exact (Syntax.ident (plain _ ok)).grant (valid.forms _ ident (by simp [named]))

private theorem list {P : Reading α} {A : Vive.Surface.Cursor → Prop}
    (move : ∀ {s t}, A s → Span s t → A t)
    (render : ∀ {s x t}, A s → P s x t → Syntax g rule s t)
    (step : ∀ {s x t}, P s x t → Span s t ∧ s.pos < t.pos)
    (plain : A s) (h : Series P (Probe true ",") s xs t) :
    ∃ u, Syntax g rule s u ∧ Syntax g (many (seq (literal ",") rule)) u t := by
  induction h with
  | last one end_ =>
    unfold Probe at end_
    split at end_
    · cases end_.1
    · rw [←end_.2]; exact ⟨_,render plain one,.none⟩
  | next one more _ ih =>
    unfold Probe at more
    split at more
    next mark =>
      obtain ⟨_,rfl⟩ := more
      simp only [Bool.true_and,beq_iff_eq] at mark
      obtain ⟨u,name_,tail⟩ := ih (move plain ((step one).1.trans .advance))
      exact ⟨_,render plain one,((Syntax.literal mark).seq name_).more tail⟩
    next => cases more.1

theorem local_names (valid : Schema g) (plain : PlainNames s) (h : Declared.LocalNames s ns t) :
    ∃ u, Syntax g localName s u ∧ Syntax g (many (seq (optional (literal ",")) localName)) u t := by
  have item {a b k} (names : PlainNames a) (one : Declared.LocalName a k b) : Syntax g localName a b := by
    unfold Declared.LocalName at one
    split at one
    · rename_i dots
      rw [←one.2]
      exact (Syntax.literal dots).grant (valid.forms _ _ (by simp [named]))
    · exact (first valid names one).grant (valid.forms _ _ (by simp [named]))
  induction h with
  | last one stop =>
    rw [←stop.2]
    exact ⟨_,item plain one,.none⟩
  | next one more _ ih =>
    obtain ⟨_,_,p⟩ := more
    obtain ⟨_,next,tail⟩ := ih ((plain.span one.span.1).span p.span)
    refine ⟨_,item plain one,(Syntax.seq ?_ next).more tail⟩
    unfold Probe at p
    split at p <;> rw [←p.2]
    · rename_i comma
      exact (Syntax.literal (beq_iff_eq.mp (Bool.and_eq_true_iff.mp comma).2)).present
    · exact .absent

theorem formals (valid : Schema g) (plain : PlainNames s) (h : Series (Binder false) (Probe true ",") s ns t) :
    Syntax g (ref "family-names") s t := by
  obtain ⟨_,start_,tail⟩ := list PlainNames.span (first valid) Binder.span plain h
  exact (start_.seq tail).grant (valid.forms _ names (by simp [named]))

private theorem modifier (h : Declared.Mode k s m t) : Syntax g (optional mode) s t := by
  unfold Declared.Mode at h
  split at h
  · rw [←h.2]
    unfold Vive.Surface.Frame.DeclarationFamily.mode?
    split
    · exact (Syntax.literal (by assumption)).right.right.present
    · exact (Syntax.literal (by assumption)).left.present
    · exact (Syntax.literal (by assumption)).left.right.present
    · exact .absent
  · rw [←h.2]; exact .absent

private theorem marked (valid : Schema g) (src : Input s) (h : Declared.Formal kind s f t) :
    Syntax g formal s t := by
  obtain ⟨m,p,u,w,chosen,n,tag,tail⟩ := h
  have start_ := first valid (src.span chosen.span).plain n
  have ty : Syntax g (optional annotation) u w := by
    unfold Declared.Input at tag
    split at tag
    next capture =>
      obtain ⟨id,_,rfl⟩ := tag
      exact ((Syntax.literal capture.2).seq (Syntax.ident id)).present
    next =>
      cases tag.2
      exact .absent
  have suffix_ : Syntax g (optional fallback) w t := by
    unfold Declared.Fallback at tail
    split at tail
    next mark =>
      obtain ⟨_,read,_⟩ := tail
      exact ((Syntax.literal mark).seq (textual valid read)).present
    next =>
      cases tail.2
      exact .absent
  exact ((modifier chosen).seq (start_.seq (ty.seq suffix_))).grant (valid.forms _ _ (by simp [named]))

theorem optional_names (valid : Schema g) (plain : Input s)
    (h : if (token s).text = ")" then ns = #[] ∧ advance s = t else Declared.Members kind true s ns t) :
    Syntax g (seq (optional (ref "template-names")) (literal ")")) s t := by
  split at h
  · rename_i close
    rw [←h.2]; exact Syntax.absent.seq (Syntax.literal close)
  · obtain ⟨_,_,u,items,mark,rfl⟩ := h
    obtain ⟨_,one,rest⟩ := list Input.span (marked valid) Declared.Formal.span plain items
    have form_ : Syntax g (ref "template-names") s u :=
      (one.seq rest).grant (valid.forms _ _ (by simp [named,sequence]))
    exact form_.present.seq (Syntax.literal mark)

private theorem grouped (valid : Schema g) (plain : PlainNames s)
    (h : Series (Binder false) (MoreNames false selecting) s xs t) :
    ∃ u, Syntax g parameter s u ∧ Syntax g (many parameter) u t := by
  induction h with
  | last one end_ =>
    rw [←end_.same]
    exact ⟨_,first valid plain one,.none⟩
  | next one more _ ih =>
    cases more.same
    obtain ⟨_,name_,rest⟩ := ih (plain.span one.span.1)
    exact ⟨_,first valid plain one,name_.more rest⟩

theorem binder (valid : Schema g) (plain : PlainNames s) (mark : Probe true "(" s tuple u)
    (ns : Parameters tuple u xs t false selecting) :
    Syntax g (ref "family-parameters") s t := by
  unfold Probe at mark
  split at mark
  next op =>
    obtain ⟨rfl,rfl⟩ := mark
    simp only [Bool.true_and,beq_iff_eq] at op
    obtain ⟨_,v,params,close,rfl⟩ := ns
    have p := (Syntax.literal op).seq ((formals valid plain.advance params).seq (Syntax.literal close))
    exact p.grant (valid.forms _ (paren (ref "family-names")) (by simp [named]))
  next =>
    obtain ⟨rfl,rfl⟩ := mark
    obtain ⟨_,v,params,rfl⟩ := ns
    obtain ⟨_,one,rest⟩ := grouped valid plain params
    exact (one.seq rest).grant (valid.forms _ (adjacentItems parameter) (by simp [named]))


theorem selectionHead (valid : Schema g) (plain : PlainNames s) (h : Head false s b t) :
    Syntax g (ref "family-parameters") s t := by
  obtain ⟨u,v,op,index,params,_⟩ := h
  unfold Ordinal at index
  split at index
  · cases index.2
    exact binder valid plain op params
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
    obtain ⟨_,one,rest⟩ := grouped valid (plain.span idx.span.1).advance values
    exact ((first valid plain idx).seq ((Syntax.literal comma).seq (one.seq rest))).grant
      (valid.forms _ indexedParameters (by simp [named]))

private theorem plainSeries (valid : Schema g) (plain : Input s)
    (h : Series (Declared.Formal kind) Declared.More s ns t) : Syntax g (many formal) s t := by
  induction h with
  | last item end_ => rw [←end_.2]; exact (marked valid plain item).more .none
  | next item more _ ih =>
    obtain ⟨_,rfl⟩ := more
    exact (marked valid plain item).more (ih (plain.span item.span.1))

theorem plain_names (valid : Schema g) (plain : Input s)
    (h : if Declared.more s then Declared.Members kind false s ns t else ns = #[] ∧ s = t) :
    Syntax g (many formal) s t := by
  split at h
  · obtain ⟨_,_,u,vs,rfl⟩ := h
    exact plainSeries valid plain vs
  · rw [←h.2]; exact .none

end Form

end ViveProofs.Parser.Family
