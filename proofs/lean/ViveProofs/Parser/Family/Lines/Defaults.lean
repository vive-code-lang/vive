-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Projection.Selection

/-! A scoped default may replace a capture name by its private spelling.
    The original substitution never drops a newline since it only
    replaces identifier tokens. A second substitution remains on one line. -/
namespace ViveProofs.Parser.Family.Lines
open Vive.Surface.Frame
open DeclarationFamily (Operand Use)
open Diagnostics.Substitution (parts parts_source text_eq identifier Segment)

private theorem token_clean {c : Char} {cs : List Char}
    (h : (Diagnostics.Substitution.token q env c cs).value? = some v) : '\n' ∉ (Diagnostics.Substitution.token q env c cs).original := by
  have tail : '\n' ∉ cs.takeWhile identifier := by
    clear h
    induction cs with
    | nil => simp
    | cons x xs ih =>
      by_cases q : x = '\n'
      · subst x; have no : identifier '\n' = false := by decide
        simp [no]
      · cases e : identifier x <;> simp [e,Ne.symm q,ih]
  have neq : '\n' ≠ c := by
    rintro rfl
    have no : '\n'.isAlpha = false := by decide
    simp [Diagnostics.Substitution.token,no] at h
  simp only [Diagnostics.Substitution.token] at h ⊢
  repeat' first | split | solve | simp_all

private theorem parts_clean (env : Substitution.Bindings) (cs : List Char)
    (m : p ∈ parts env cs q) (h : p.value? = some v) : '\n' ∉ p.original := by
  fun_induction parts env cs q
  · simp [parts] at m
  · rename_i c xs part ih
    rw [parts,List.mem_cons] at m
    rcases m with rfl|later
    · exact token_clean h
    · exact ih later

private theorem original (h : Single (Substitution.text src env)) : Single src := by
  rw [text_eq] at h
  intro bad
  rw [←parts_source env src.toList] at bad
  obtain ⟨p,mem,non⟩ := List.mem_flatMap.mp bad
  cases pick : p.value? with
  | none => exact h (List.mem_flatMap.mpr ⟨p,mem,by simpa [Segment.output,pick] using non⟩)
  | some v => exact parts_clean _ _ mem pick non

private def SingleDefault (x : Operand) :=
  ∀ src, x.default? = some src → x.begin_.pos = x.last.pos → Single src

private theorem given (h : Declared.Chosen p sep params s xs t) : ∀ x ∈ xs, SingleDefault x := by
  induction h with
  | nil => simp
  | cons _ one _ rest =>
    refine List.forall_mem_cons.mpr ⟨?_,rest⟩
    intro _ _ bad
    rw [one.2] at bad
    exact (Nat.ne_of_lt one.progress.2 bad).elim

private theorem defaults (h : Declared.Defaults s env fs xs) : ∀ x ∈ xs, SingleDefault x := by
  induction fs generalizing env xs with
  | nil => cases h; simp
  | cons _ _ ih =>
    obtain ⟨src,eq,one,_,more,rfl⟩ := h
    refine List.forall_mem_cons.mpr ⟨?_,ih more⟩
    intro value v _
    have same : value = src := Option.some.inj (v.symm.trans eq)
    subst value
    split at one
    · exact one
    · exact original one

private theorem inserts (h : Declared.Inserts origin gap fs xs) (wide : gap.last.pos = gap.begin_.pos + 1) :
    ∀ x ∈ xs, SingleDefault x := by
  induction h with
  | empty => simp
  | more one _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_,ih⟩
    obtain ⟨_,_,rfl⟩ := one
    intro _ _ bad
    change gap.begin_.pos = gap.last.pos at bad
    omega

private theorem arranged (h : Declared.Arranged origin p fs s xs t) :
    ∀ x ∈ xs, SingleDefault x := by
  unfold Declared.Arranged at h
  split at h
  · dsimp only [Declared.Positional] at h
    split at h
    · obtain ⟨_,_,one,tail,rfl⟩ := h
      exact List.forall_mem_append.mpr ⟨given one,defaults tail⟩
    · exact given h
  · contradiction
  · obtain ⟨_,raw,_,_,_,_,wide,more,rfl⟩ := h
    have all := given raw
    exact List.forall_mem_append.mpr
      ⟨List.forall_mem_append.mpr ⟨fun _ m => all _ (List.mem_of_mem_take m), inserts more wide⟩,
        fun _ m => all _ (List.mem_of_mem_drop m)⟩

def Omitted (u : Use) := ∀ x ∈ u.omitted, Single x.2

theorem omitted (doc : Declared.Document (Declared.Application origin fs mode) path source n u) : Omitted u := by
  obtain ⟨ts,scan,t,spec,_⟩ := doc
  obtain ⟨_,_,_,name,_,_,_,xs,⟨_,hs,_⟩,eq⟩ := spec
  rw [eq]
  intro x m
  simp only [DeclarationFamily.bound] at m
  split at m
  · simp at m
  · obtain ⟨v,have_,hit⟩ := List.mem_filterMap.mp m
    cases b : v.default? <;> simp [b] at hit
    obtain ⟨pos,rfl⟩ := hit
    exact arranged hs v have_ _ b pos.2

theorem Omitted.scoped (h : Omitted u) : Omitted (u.scoped n active) := by
  unfold Omitted DeclarationFamily.Use.scoped
  dsimp only
  split <;> exact h

theorem marking (src : String) (env : Substitution.Bindings) (keys : LocalKeys) (file : String) :
    (DeclarationFamily.markedDefault src env keys file).1 = Substitution.text src env := by
  simp only [DeclarationFamily.markedDefault,Substitution.text,Diagnostics.Substitution.scan_eq]
  apply String.ext
  simp only [Diagnostics.Substitution.fold_text]

theorem completed (h : Environment u.bindings) (srcs : Omitted u) :
    Environment u.completed.bindings := by
  unfold Use.completed DeclarationFamily.scopedArguments
  simp only [Id.run]
  split
  · exact h
  · simp only [Array.forIn_pure_yield_eq_foldl,List.forIn_pure_yield_eq_foldl,
        pure_bind,bind_pure]
    simp only [List.forIn_eq_foldlM,bind,pure,Functor.map,←List.foldl_eq_foldlM]
    let good (s : ForInStep (MProd Substitution.Bindings (MProd Substitution.Bindings LocalKeys))) :=
      Environment s.value.1 ∧ Environment s.value.2.1
    apply (show ∀ s, good s → Environment s.value.1 from fun _ h => h.1)
    apply List.foldlRecOn (motive := good)
    · refine ⟨h,?_⟩
      apply List.foldlRecOn (motive := Environment)
      · rw [←Array.foldl_toList]
        apply List.foldlRecOn (motive := Environment)
        · exact h
        · exact fun _ prev _ _ => prev.erase _
      · exact fun _ prev _ _ => prev.erase _
    intro step prev x mem
    cases step with
    | done => exact prev
    | yield st =>
      have one : Single (DeclarationFamily.markedDefault x.2 st.2.1 st.2.2 u.family.file).1 := by
        rw [marking]; exact substituted_text (srcs _ mem) prev.2
      dsimp only
      split <;> exact ⟨prev.1.insert _ one,prev.2.insert _ one⟩

end ViveProofs.Parser.Family.Lines
