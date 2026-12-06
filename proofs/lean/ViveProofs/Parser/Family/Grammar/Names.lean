-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Shapes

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

private theorem list (valid : Schema g) (plain : PlainNames s)
    (h : Series (Binder false) (Probe true ",") s xs t) :
    ∃ u, Syntax g parameter s u ∧ Syntax g (many (seq (literal ",") parameter)) u t := by
  induction h with
  | last one end_ =>
    unfold Probe at end_
    split at end_
    · cases end_.1
    · rw [←end_.2]; exact ⟨_,first valid plain one,.none⟩
  | next one more _ ih =>
    unfold Probe at more
    split at more
    next mark =>
      obtain ⟨_,rfl⟩ := more
      simp only [Bool.true_and,beq_iff_eq] at mark
      obtain ⟨u,name_,tail⟩ := ih (plain.span one.span.1).advance
      exact ⟨_,first valid plain one,((Syntax.literal mark).seq name_).more tail⟩
    next => cases more.1

theorem formals (valid : Schema g) (plain : PlainNames s) (h : Series (Binder false) (Probe true ",") s ns t) :
    Syntax g (ref "family-names") s t := by
  obtain ⟨_,start_,tail⟩ := list valid plain h
  exact (start_.seq tail).grant (valid.forms _ names (by simp [named]))

theorem optional_names (valid : Schema g) (plain : PlainNames s) (h : Declared.Formals s ns t) :
    Syntax g (seq (optional (ref "family-names")) (literal ")")) s t := by
  unfold Declared.Formals at h
  split at h
  next close => rw [←h.2]; exact Syntax.absent.seq (Syntax.literal close)
  next =>
    obtain ⟨_,u,items,mark,rfl⟩ := h
    exact (formals valid plain items).present.seq (Syntax.literal mark)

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

private theorem plainSeries (valid : Schema g) (plain : PlainNames s)
    (h : Series (Binder false) Declared.More s ns t) : Syntax g (many parameter) s t := by
  induction h with
  | last item end_ => rw [←end_.2]; exact (first valid plain item).more .none
  | next item more _ ih =>
    obtain ⟨_,rfl⟩ := more
    exact (first valid plain item).more (ih (plain.span item.span.1))

theorem plain_names (valid : Schema g) (plain : PlainNames s) (h : Declared.PlainFormals s ns t) :
    Syntax g (many parameter) s t := by
  unfold Declared.PlainFormals at h
  split at h
  · exact plainSeries valid plain h.1
  · rw [←h.2]; exact .none

end Form

end ViveProofs.Parser.Family
