-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Named.Document

/-! A supplied range retains the explicitly parsed prefix and suffix.
    Required names preserve the marker and add its worker roles to the caller's bindings.
    Optional inputs keep the same defaults as a positional call. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Frame (TemplateFormal RowOrigin)
open Frame.DeclarationFamily (Operand optional defaultOperand
  supply binding visibleRole rangeRoles provided layout fill readRange arguments)

namespace Declared

def Inserted (origin : Option RowOrigin) (gap : Operand) (f : TemplateFormal) (x : Operand) :=
  if optional f then Default gap.begin_ f x else
    let text := (origin.bind fun row => row.caller[f.key]?).getD f.key
    visibleRole origin gap f ∧ '\n' ∉ text.toList ∧
      x = {gap with toTemplateFormal := f, text, supplied? := some (rangeRoles origin gap f text (binding origin f.key).2)}

theorem inserted_iff : supply origin gap f = some x ↔ Inserted origin gap f x := by
  unfold supply Inserted
  by_cases h : optional f
  · simp [h,default_iff]
  simp only [h,↓reduceIte]
  have name : (binding origin f.key).1 = (origin.bind fun row => row.caller[f.key]?).getD f.key := rfl
  rw [←name]
  cases binding origin f.key with
  | mk text roles =>
    simp only [←Text.contains_iff]
    cases allowed : visibleRole origin gap f <;> cases fresh : text.contains '\n' <;>
      simp [guard,failure,allowed,fresh,eq_comm]

/-- A forwarded input keeps each component's issuing module, any
    resolved fragment target and the private marks on the operand. -/
theorem Inserted.supplied (h : Inserted (some row) gap f x) (required : optional f = false)
    (value : row.caller[f.key]? = some text) (entry : row.fragment.bind (·.keys[f.key]?) = some arg)
    (input : arg.declared = false) :
    x.text = text ∧ ∃ roles, x.supplied? = some roles ∧
      roles.modules = arg.modules ∧ roles.target? = arg.target? ∧ roles.marks = arg.marks := by
  simp only [Inserted,required,Bool.false_eq_true,↓reduceIte,Option.some_bind,value,Option.getD_some] at h
  obtain ⟨_,_,rfl⟩ := h
  refine ⟨rfl,_,rfl,?_⟩
  let src := Frame.TokenOrigin.bound f.key (some arg) 0
  simp only [rangeRoles,Option.elim_some]
  split <;> cases hole : row.holeAt? text.toSubstring (fun _ => src) <;>
    by_cases empty : src.uses row = [] <;>
    simp [binding,Frame.LocalKey.offer,value,entry,input,src,hole,empty]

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
    · obtain ⟨_,_,_,rfl⟩ := first; simp [ih]
    · obtain ⟨_,_,rfl⟩ := first; simp [ih]

def Replaced (origin : Option RowOrigin) (args : List Operand) (i : Nat) (missing : List TemplateFormal)
    (xs : List Operand) :=
  ∃ gap middle, args[i]? = some gap ∧ gap.site.text = ".." ∧ gap.last.pos = gap.begin_.pos + 1 ∧
    Inserts origin gap missing middle ∧ xs = args.take i ++ middle ++ args.drop (i+1)

theorem replaced_iff : fill origin args i missing = some xs ↔ Replaced origin args i missing xs := by
  unfold fill Replaced
  simp only [Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq,inserts_iff]
  constructor
  · rintro ⟨g,hit,_,ok,ys,new,eq⟩
    have fit : g.site.text = ".." ∧ g.last.pos = g.begin_.pos+1 := by
      by_cases fit : g.site.text = ".." ∧ g.last.pos = g.begin_.pos+1
      · exact fit
      · simp [guard,fit,failure] at ok
    exact ⟨g,ys,hit,fit.1,fit.2,new,eq.symm⟩
  · rintro ⟨g,ys,hit,m,l,new,rfl⟩
    exact ⟨g,hit,(),by simp [guard,m,l],ys,new,rfl⟩

def Expanded (origin : Option RowOrigin) (p : Bool) (fs omitted : List TemplateFormal) (i : Nat)
    (s : Cursor) (xs : List Operand) (t : Cursor) :=
  let given := provided fs i omitted.length
  ∃ args, Chosen p false given.length given s args t ∧ Replaced origin args i omitted xs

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

def Arranged (origin : Option RowOrigin) (p : Bool) (fs : List TemplateFormal) (s : Cursor)
    (xs : List Operand) (t : Cursor) :=
  match (layout p s fs).1 with
  | .direct => Chosen p false (layout p s fs).2 fs s xs t
  | .invalid => False
  | .gap left _ omitted _ => Expanded origin p fs omitted left.length s xs t

theorem arranged_iff : Reads (arguments origin p fs) s xs t ↔ Arranged origin p fs s xs t := by
  unfold arguments Arranged
  simp only [reads_bind,reads_get,and_assoc,exists_eq_left']
  cases e : (layout p s fs).1 <;> simp [e,chosen_iff,expanded_iff]

theorem Arranged.raw (h : Arranged origin p fs s xs t) :
    ∃ n params args, Chosen p false n params s args t := by
  unfold Arranged at h
  split at h
  · exact ⟨_,_,_,h⟩
  · contradiction
  · obtain ⟨_,raw,_⟩ := h; exact ⟨_,_,_,raw⟩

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

theorem layout_bounds (h : (layout p s fs).1 = .gap left marker mid right) :
    left.length + mid.length + right.length = fs.length ∧ mid = (fs.drop left.length).take mid.length := by
  simp only [layout] at h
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
