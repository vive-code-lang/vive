-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Shapes

/-! Ordered parameter names, including the optional parameter list of
    a named declaration or fragment. -/
namespace ViveProofs.Parser.Family
open Grammar.Rule (seq ref literal many optional)

namespace Form

private theorem first (plain : PlainNames s) (h : Name s word_ t) : Syntax g ident s t := by
  rw [←h.2.2]
  exact Syntax.ident (plain _ h.1)

private theorem list (plain : PlainNames s) (h : Series Name (Probe true ",") s xs t) :
    ∃ u, Syntax g ident s u ∧ Syntax g (many (seq (literal ",") ident)) u t := by
  induction h with
  | last one end_ =>
    unfold Probe at end_
    split at end_
    · cases end_.1
    · rw [←end_.2]; exact ⟨_,first plain one,.none⟩
  | next one more _ ih =>
    unfold Probe at more
    split at more
    next mark =>
      obtain ⟨_,rfl⟩ := more
      simp only [Bool.true_and,beq_iff_eq] at mark
      obtain ⟨u,name_,tail⟩ := ih (plain.span one.span.1).advance
      exact ⟨_,first plain one,((Syntax.literal mark).seq name_).more tail⟩
    next => cases more.1

theorem formals (valid : Schema g) (plain : PlainNames s) (h : Series Name (Probe true ",") s ns t) :
    Syntax g (ref "family-names") s t := by
  obtain ⟨_,start_,tail⟩ := list (g:=g) plain h
  exact (start_.seq tail).grant (valid.forms _ names (by simp [named]))

theorem optional_names (valid : Schema g) (plain : PlainNames s) (h : Declared.Formals s ns t) :
    Syntax g (seq (optional (ref "family-names")) (literal ")")) s t := by
  unfold Declared.Formals at h
  split at h
  next close => rw [←h.2]; exact Syntax.absent.seq (Syntax.literal close)
  next =>
    obtain ⟨_,u,items,mark,rfl⟩ := h
    exact (formals valid plain items).present.seq (Syntax.literal mark)

theorem binder (valid : Schema g) (plain : PlainNames s) (mark : Probe true "(" s tuple u) (ns : Parameters tuple u xs t) :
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
    cases params with
    | last one end_ =>
      rw [←end_.2]
      exact (first plain one).grant (valid.forms _ ident (by simp [named]))
    | next _ more _ => cases more.1

end Form

end ViveProofs.Parser.Family
