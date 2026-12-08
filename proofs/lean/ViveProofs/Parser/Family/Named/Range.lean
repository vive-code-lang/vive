-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Named.Document

/-! A supplied range retains the explicitly parsed prefix and suffix.
    Each inserted value has the grammar of a template argument, the
    position of its marker and the enclosing binding's private marks. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Frame (TemplateFormal RowOrigin)
open Frame.DeclarationFamily (Operand readLine textual supply binding provided layout fill readRange arguments)

namespace Declared

def Inserted (origin : Option RowOrigin) (gap : Operand) (f : TemplateFormal) (x : Operand) :=
  ∃ text, Document (Textual false) gap.begin_.path (binding origin f.key).1 gap.site.line text ∧
    x = {gap with key:=f.key, text, input:=f.input, supplied?:=some (binding origin f.key).2}

theorem inserted_iff : supply origin gap f = some x ↔ Inserted origin gap f x := by
  unfold supply Inserted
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

theorem Inserts.length (h : Inserts origin gap fs xs) : xs.length = fs.length := by
  induction h <;> simp_all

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

/-- Each omitted argument uses exactly the bindings to its left and
    occupies no tokens. A required argument cannot be supplied here. -/
def Defaults (s : Cursor) (env : Frame.Substitution.Bindings) : List TemplateFormal → List Operand → Prop
  | [], xs => xs = []
  | f::fs, xs => ∃ src, f.input = .fallback src ∧
      let value := Frame.Substitution.text src env
      '\n' ∉ value.toList ∧ ∃ ys, Defaults s (env.insert f.key value) fs ys ∧ xs = ⟨f.key,value,s,s,f.input,none⟩ :: ys

theorem defaults_iff : Frame.DeclarationFamily.fillDefaults s env fs = some xs ↔ Defaults s env fs xs := by
  induction fs generalizing env xs with
  | nil => simp [Frame.DeclarationFamily.fillDefaults,Defaults,eq_comm]
  | cons f fs ih =>
    cases h : f.input <;> simp [Frame.DeclarationFamily.fillDefaults,Defaults,h,
      Option.bind_eq_bind,Option.bind_eq_some,ih,eq_comm (a:=xs),guard,Bool.eq_false_iff,Text.contains_iff]

theorem Defaults.keys (h : Defaults s env fs xs) : xs.map (·.key) = fs.map (·.key) := by
  induction fs generalizing env xs with
  | nil => cases h; rfl
  | cons f fs ih =>
    obtain ⟨_,_,_,_,rest,rfl⟩ := h
    exact congrArg (f.key :: ·) (ih rest)

def Positional (p policy : Bool) (fs : List TemplateFormal) (s : Cursor) (xs : List Operand) (t : Cursor) :=
  let n := Frame.DeclarationFamily.explicitCount p policy s
  if fs.any Frame.DeclarationFamily.optional ∧ n < fs.length then
    ∃ ys zs, Chosen p false (fs.take n) s ys t ∧
      Defaults t (Std.HashMap.ofList (ys.map fun x => (x.key,x.text))) (fs.drop n) zs ∧ xs = ys ++ zs
  else Chosen p false fs s xs t

theorem positional_iff : Reads (Frame.DeclarationFamily.positional p policy fs) s xs t ↔
    Positional p policy fs s xs t := by
  unfold Frame.DeclarationFamily.positional Positional
  by_cases has : fs.any Frame.DeclarationFamily.optional
  · by_cases full : Frame.DeclarationFamily.explicitCount p policy s ≥ fs.length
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

theorem Positional.keys (h : Positional p policy fs s xs t) : xs.map (·.key) = fs.map (·.key) := by
  dsimp only [Positional] at h
  split at h
  · obtain ⟨_,_,given,rest,rfl⟩ := h
    rw [List.map_append,given.keys,rest.keys,←List.map_append,List.take_append_drop]
  · exact h.keys

def Arranged (origin : Option RowOrigin) (p : Bool) (fs : List TemplateFormal) (s : Cursor)
    (xs : List Operand) (t : Cursor) (policy := false) :=
  match layout p s fs policy with
  | .direct => Positional p policy fs s xs t
  | .invalid => False
  | .gap left _ omitted _ => Expanded origin p fs omitted left.length s xs t

theorem arranged_iff : Reads (arguments origin p fs policy) s xs t ↔ Arranged origin p fs s xs t policy := by
  unfold arguments Arranged
  simp only [reads_bind,reads_get,and_assoc,exists_eq_left']
  cases e : layout p s fs policy <;> simp [e,positional_iff,expanded_iff]

theorem Arranged.raw (h : Arranged origin p fs s xs t policy) :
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

theorem layout_bounds (h : layout p s fs policy = .gap left marker mid right) :
    left.length + mid.length + right.length = fs.length ∧ mid = (fs.drop left.length).take mid.length := by
  unfold layout at h
  split at h
  · exact alignment h
  · cases h

theorem Arranged.length (h : Arranged origin p fs s xs t policy) : xs.length = fs.length := by
  unfold Arranged at h
  split at h
  · simpa using congrArg List.length h.keys
  · contradiction
  · rename_i left marker mid right eq
    have bound := (layout_bounds eq).1
    obtain ⟨args,raw,_,body,_,_,_,ins,rfl⟩ := h
    have n := ins.length
    have total := raw.length
    simp only [provided,List.length_append,List.length_take,List.length_drop,List.length_cons,List.length_nil] at total ⊢
    omega

end Declared

end ViveProofs.Parser.Family
