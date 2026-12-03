-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.FrameRef

/-! The frame-clause production describes the token rows used in
    an expose or state declaration, including its newline. -/
namespace ViveProofs.CoreSyntax.Ebnf.FrameRules
open Grammar.Rule (ref token many)
open Header (Name)

def Ids (ns : List String) := ∀ n ∈ ns, Name n

private theorem name_list : Accepts g (many (token "NAME")) ws ↔ Ids ws := by
  constructor
  · intro h
    generalize same : many (token "NAME") = shape at h
    induction h with
    | nil => simp [Ids]
    | more first _ _ ih =>
      cases same
      obtain ⟨n,rfl,ok⟩ := name_iff.mp first
      exact List.forall_mem_cons.mpr ⟨ok,ih rfl⟩
    | _ => cases same
  · intro h
    induction ws with
    | nil => exact .nil
    | cons n ns ih =>
      obtain ⟨ok,tail⟩ := List.forall_mem_cons.mp h
      exact .more (name_iff.mpr ⟨n,rfl,ok⟩) (ih tail)

def Line (words : List String) :=
  (∃ ns, words = "expose"::ns ∧ Ids ns) ∨ ∃ n ns, words = "state"::n::ns ∧ Name n ∧ Ids ns

theorem clause_iff (r : FrameRules g) : Accepts g (ref "frame-clause") ts ↔ ∃ ws, Line ws ∧ ts = ws ++ ["\n"] := by
  rw [reference r.line,clause,sequence]
  simp only [choice,keyword,name_first,name_list,newline_iff]
  constructor
  · rintro ⟨ws,_,rfl,read,rfl⟩
    refine ⟨ws,?_,rfl⟩
    rcases read with names | ⟨_,rfl,n,ns,rfl,id_,ids⟩
    · exact .inl names
    · exact .inr ⟨_,_,rfl,id_,ids⟩
  · rintro ⟨ws,names | ⟨n,ns,rfl,id_,ids⟩,rfl⟩
    · exact ⟨_,_,rfl,.inl names,rfl⟩
    · exact ⟨_,_,rfl,.inr ⟨_,rfl,_,_,rfl,id_,ids⟩,rfl⟩

private theorem member_ids (f : Schemas.Proper fr) (live : Schemas.Members fr xs) : Ids xs := by
  intro n m
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp (live.2 n m)
  exact f.fields _ mem

theorem clause_shape (f : Schemas.Proper fr) (read : Schemas.Clause fr ws next) : Line ws := by
  cases read with
  | state n fs _ _ => exact .inr ⟨_,_,rfl,n,member_ids f fs⟩
  | expose fs _ => exact .inl ⟨_,rfl,fun n h => member_ids f fs n (List.mem_append_right _ h)⟩

theorem schema_lines (f : Schemas.Proper fr) (read : Schemas.Clauses fr lines next) : ∀ l ∈ lines, Line l.words := by
  induction read with
  | done => simp
  | more h _ ih => exact List.forall_mem_cons.mpr ⟨clause_shape f h,ih (h.proper f)⟩

end ViveProofs.CoreSyntax.Ebnf.FrameRules

