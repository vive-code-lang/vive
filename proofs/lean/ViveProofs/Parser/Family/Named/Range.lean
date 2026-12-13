-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Named.Document

/-! A supplied range retains the explicitly parsed prefix and suffix.
    Required names preserve the marker and the caller's bindings.
    Optional inputs keep the same defaults as a positional call. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Frame (TemplateFormal RowOrigin)
open Frame.DeclarationFamily (Operand readLine textual optional defaultOperand supply binding provided layout fill readRange arguments)

namespace Declared

/-- Only a declared default can supply an operand without caller tokens. -/
def Default (s : Cursor) (f : TemplateFormal) (x : Operand) :=
  ∃ src, f.default? = some src ∧ '\n' ∉ src.toList ∧ x = ⟨f,src,s,s,some {}⟩

theorem default_iff : defaultOperand s f = some x ↔ Default s f x := by
  cases h : f.default? <;> simp [defaultOperand,Default,h,Option.bind_eq_bind,Option.bind_eq_some,eq_comm (a:=x),guard,Bool.eq_false_iff,Text.contains_iff]

def Inserted (origin : Option RowOrigin) (gap : Operand) (f : TemplateFormal) (x : Operand) :=
  if optional f then Default gap.begin_ f x else
    ∃ text, Document Textual gap.begin_.path (binding origin f.key).1 gap.site.line text ∧
      x = {gap with toTemplateFormal:=f, text, supplied?:=some (binding origin f.key).2}

theorem inserted_iff : supply origin gap f = some x ↔ Inserted origin gap f x := by
  unfold supply Inserted
  by_cases h : optional f
  · simp [h,default_iff]
  simp only [h,↓reduceIte]
  cases hb : binding origin f.key with
  | mk raw roles =>
    simp only [←readLine_iff textual_iff]
    cases got : readLine textual gap.begin_.path raw gap.site.line <;> simp [got,Except.toOption,eq_comm]

inductive Inserts (origin : Option RowOrigin) (gap : Operand) : List TemplateFormal → List Operand → Prop
  | empty : Inserts origin gap [] []
  | more (first : Inserted origin gap f x) (rest : Inserts origin gap fs xs) :
      Inserts origin gap (f::fs) (x::xs)

theorem inserts_iff : fs.mapM (supply origin gap) = some xs ↔ Inserts origin gap fs xs := by
  induction fs generalizing xs with
  | nil =>
    simp only [List.mapM_nil]
    constructor
    · intro h; cases h; exact .empty
    · intro h; cases h; rfl
  | cons f fs ih =>
    rw [List.mapM_cons]
    constructor
    · intro h
      cases one : supply origin gap f with
      | none => simp [one] at h
      | some x =>
        cases tail : fs.mapM (supply origin gap) with
        | none => simp [one,tail] at h
        | some ys =>
          simp [one,tail] at h
          rw [←h]; exact .more (inserted_iff.mp one) (ih.mp tail)
    · intro h
      cases h with
      | more first rest => simp [inserted_iff.mpr first, ih.mpr rest]

theorem Inserts.keys (h : Inserts origin gap fs xs) : xs.map (·.key) = fs.map (·.key) := by
  induction h with
  | empty => rfl
  | more first _ ih =>
    unfold Inserted at first
    split at first
    · obtain ⟨_,_,_,rfl⟩ := first
      simp [ih]
    · obtain ⟨_,_,rfl⟩ := first
      simp [ih]

def Replaced (origin : Option RowOrigin) (args : List Operand) (i : Nat) (missing : List TemplateFormal)
    (xs : List Operand) :=
  ∃ gap middle, args[i]? = some gap ∧ gap.site.text = ".." ∧ gap.last.pos = gap.begin_.pos + 1 ∧
    Inserts origin gap missing middle ∧ xs = args.take i ++ middle ++ args.drop (i+1)

theorem replaced_iff : fill origin args i missing = some xs ↔ Replaced origin args i missing xs := by
  unfold fill Replaced
  simp only [Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq,inserts_iff]
  constructor
  · rintro ⟨g,hit,unit,ok,ys,new,eq⟩
    have fit : g.site.text = ".." ∧ g.last.pos = g.begin_.pos+1 := by
      by_cases fit : g.site.text = ".." ∧ g.last.pos = g.begin_.pos+1
      · exact fit
      · simp [guard,fit,failure] at ok
    exact ⟨g,ys,hit,fit.1,fit.2,new,eq.symm⟩
  · rintro ⟨g,ys,hit,m,l,new,rfl⟩
    exact ⟨g,hit,(),by simp [guard,m,l],ys,new,rfl⟩

def Expanded (origin : Option RowOrigin) (p : Bool) (fs omitted : List TemplateFormal) (i : Nat)
    (s : Cursor) (xs : List Operand) (t : Cursor) :=
  ∃ args, Chosen p false (provided fs i omitted.length) s args t ∧ Replaced origin args i omitted xs

theorem expanded_iff : Reads (readRange origin p fs omitted i) s xs t ↔ Expanded origin p fs omitted i s xs t := by
  unfold readRange Expanded
  simp only [reads_bind,chosen_iff]
  constructor
  · rintro ⟨args,u,have_,done⟩
    cases put : fill origin args i omitted with
    | none => simp [put] at done
    | some ys =>
      simp [put] at done
      obtain ⟨rfl,rfl⟩ := done
      exact ⟨args,have_,replaced_iff.mp put⟩
  · rintro ⟨args,got,put⟩
    exact ⟨args,t,got,by simp [replaced_iff.mpr put]⟩

def Defaults (s : Cursor) : List TemplateFormal → List Operand → Prop
  | [], xs => xs = []
  | f::fs, xs => ∃ x, Default s f x ∧ ∃ ys, Defaults s fs ys ∧ xs = x :: ys

theorem defaults_iff : fs.mapM (defaultOperand s) = some xs ↔ Defaults s fs xs := by
  induction fs generalizing xs with
  | nil => simp [Defaults,eq_comm]
  | cons f fs ih =>
    simp [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some,default_iff,ih,Defaults,eq_comm (a:=xs)]

theorem Defaults.keys (h : Defaults s fs xs) : xs.map (·.key) = fs.map (·.key) := by
  induction fs generalizing xs with
  | nil => cases h; rfl
  | cons f fs ih =>
    obtain ⟨_,⟨_,_,_,rfl⟩,_,rest,rfl⟩ := h
    exact congrArg (f.key :: ·) (ih rest)

def Positional (p : Bool) (fs : List TemplateFormal) (s : Cursor) (xs : List Operand) (t : Cursor) :=
  let n := Frame.DeclarationFamily.explicitCount p s
  if fs.any Frame.DeclarationFamily.optional ∧ n < fs.length then
    ∃ ys zs, Chosen p false (fs.take n) s ys t ∧
      Defaults t (fs.drop n) zs ∧ xs = ys ++ zs
  else Chosen p false fs s xs t

theorem positional_iff : Reads (Frame.DeclarationFamily.positional p fs) s xs t ↔
    Positional p fs s xs t := by
  unfold Frame.DeclarationFamily.positional Positional
  by_cases has : fs.any Frame.DeclarationFamily.optional
  · by_cases full : Frame.DeclarationFamily.explicitCount p s ≥ fs.length
    · simp [has,full,Nat.not_lt.mpr full,and_assoc,exists_and_left,chosen_iff]
    · simp [has,full,Nat.lt_of_not_ge full,true_and,↓reduceIte,reads_bind,reads_get,
        and_assoc,exists_and_left,exists_eq_left',chosen_iff]
      constructor
      · rintro ⟨ys,u,have_,done⟩
        split at done
        · rename_i zs got
          obtain ⟨rfl,rfl⟩ := (reads_pure _).mp done
          exact ⟨ys,have_,zs,defaults_iff.mp got,rfl⟩
        · simp at done
      · rintro ⟨ys,have_,zs,got,rfl⟩
        exact ⟨ys,t,have_,by simp [defaults_iff.mpr got]⟩
  · simp [has,chosen_iff]

theorem Positional.keys (h : Positional p fs s xs t) : xs.map (·.key) = fs.map (·.key) := by
  dsimp only [Positional] at h
  split at h
  · obtain ⟨_,_,given,rest,rfl⟩ := h
    rw [List.map_append,given.keys,rest.keys,←List.map_append,List.take_append_drop]
  · exact h.keys

def Arranged (origin : Option RowOrigin) (p : Bool) (fs : List TemplateFormal) (s : Cursor)
    (xs : List Operand) (t : Cursor) :=
  match layout p s fs with
  | .direct => Positional p fs s xs t
  | .invalid => False
  | .gap left _ omitted _ => Expanded origin p fs omitted left.length s xs t

theorem arranged_iff : Reads (arguments origin p fs) s xs t ↔ Arranged origin p fs s xs t := by
  unfold arguments Arranged
  simp only [reads_bind,reads_get,and_assoc,exists_eq_left']
  cases e : layout p s fs <;> simp [e,positional_iff,expanded_iff]

theorem Arranged.raw (h : Arranged origin p fs s xs t) :
    ∃ params args, Chosen p false params s args t := by
  unfold Arranged at h
  split at h
  · dsimp only [Positional] at h
    split at h
    · obtain ⟨_,_,raw,_⟩ := h; exact ⟨_,_,raw⟩
    · exact ⟨_,_,h⟩
  · contradiction
  · obtain ⟨_,raw,_⟩ := h; exact ⟨_,_,raw⟩

theorem alignment (h : Frame.alignArguments parts fs id = .gap left marker mid right) :
    left.length + mid.length + right.length = fs.length ∧ mid = (fs.drop left.length).take mid.length := by
  unfold Frame.alignArguments at h
  generalize parts.span _ = pair at h
  obtain ⟨before,rest⟩ := pair
  cases rest with
  | nil => cases h
  | cons gap after_ =>
    dsimp only at h
    split at h
    · rename_i fit
      cases h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at fit
      simp only [List.length_take,List.length_drop]
      rw [Nat.min_eq_left (by omega)]
      exact ⟨by omega,rfl⟩
    · cases h

theorem layout_bounds (h : layout p s fs = .gap left marker mid right) :
    left.length + mid.length + right.length = fs.length ∧ mid = (fs.drop left.length).take mid.length := by
  unfold layout at h
  split at h
  · exact alignment h
  · cases h

theorem Arranged.keys (h : Arranged origin p fs s xs t) : xs.map (·.key) = fs.map (·.key) := by
  unfold Arranged at h
  split at h
  · exact h.keys
  · contradiction
  · rename_i left marker mid right eq
    obtain ⟨fit,part⟩ := layout_bounds eq
    obtain ⟨args,raw,_,body,_,_,_,ins,rfl⟩ := h
    rw [List.map_append,List.map_append,List.map_take,List.map_drop,raw.keys,ins.keys]
    simp only [←List.map_take,←List.map_drop,←List.map_append]
    congr 1
    have len : (fs.take left.length).length = left.length := by simp; omega
    have splice (a b : List TemplateFormal) (g : TemplateFormal) (n : Nat) (size : a.length = n) :
        (a ++ [g] ++ b).take n ++ mid ++ (a ++ [g] ++ b).drop (n+1) = a ++ (mid ++ b) := by
      subst n
      simp only [List.append_assoc,List.take_left,List.drop_append]
      rfl
    rw [provided,splice _ _ _ _ len]
    generalize hn : mid.length = n at part ⊢
    rw [←List.drop_drop,part,List.take_append_drop,List.take_append_drop]

theorem Arranged.length (h : Arranged origin p fs s xs t) : xs.length = fs.length := by
  simpa using congrArg List.length h.keys

end Declared

end ViveProofs.Parser.Family
