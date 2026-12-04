-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Memo.Frame
import ViveProofs.Diagnostics.Editor.Execution

namespace ViveProofs.Packages.Codec.Memo
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (SavedFrame Previous InputKey)
open Vive.Compiler.Package.MemoFile (Entry Header Contents decode readFrom read load)
open Diagnostics.Editor (Returned)

def Frozen (c : Contents) := c.previous.toList.map stored = c.previous.toList

def Coherent (c : Contents) := ∀ name line details, c.encoded[name]? = some (line,details) →
  ∃ p, (Std.HashMap.ofList c.previous.toList)[name]? = some p ∧ decode line = .ok (name,p.toSavedFrame,details)

private theorem snoc (xs : List Entry) (name : String) (p : Previous) :
    Std.HashMap.ofList (xs ++ [(name,p)]) = (Std.HashMap.ofList xs).insert name p := by
  have add (ys : List Entry) (s : Std.HashMap String Previous) :
      s.insertMany (ys ++ [(name,p)]) = (s.insertMany ys).insert name p := by
    induction ys generalizing s with
    | nil => simp
    | cons a as ih =>
      rcases a with ⟨k,v⟩
      simp only [List.cons_append,Std.HashMap.insertMany_cons,ih]
  cases xs with
  | nil => simp
  | cons a as =>
    rcases a with ⟨k,v⟩
    rw [List.cons_append,Std.HashMap.ofList_cons,Std.HashMap.ofList_cons,add]

private theorem push {line : String} {header : Header} (previous : Frozen c ∧ Coherent c) (h : decode line = .ok header) (key : String) :
    Frozen (c.push header line key) ∧ Coherent (c.push header line key) := by
  have pushList (ps : Array Entry) (v : Entry) : (ps.push v).toList = ps.toList ++ [v] := by simp
  rcases header with ⟨n,f,i⟩
  constructor
  · unfold Frozen Contents.push
    simp only [pushList, List.map_append, List.map_singleton]
    rw [previous.1];rfl
  · intro name text details hit
    change (c.encoded.insert n (line,i))[name]? = some (text,details) at hit
    have next : (Std.HashMap.ofList (c.push (n,f,i) line key).previous.toList)[name]? =
        ((Std.HashMap.ofList c.previous.toList).insert n (⟨f,.stored key⟩ : Previous))[name]? := by
      simp only [Contents.push, pushList]
      rw [snoc]
    rw [next]
    by_cases eq : n=name
    · subst n
      simp at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨⟨f,.stored key⟩, by simp,h⟩
    · simp [Std.HashMap.getElem?_insert,eq] at hit ⊢
      exact previous.2 _ _ _ hit

private theorem from_ (lines : Array String) (i : Nat) (prior : Frozen c ∧ Coherent c)
    (ok : readFrom lines i c = .ok v) : Frozen v ∧ Coherent v := by
  unfold readFrom at ok
  split at ok
  · obtain ⟨header,d,go⟩ := Result.bind_ok ok
    split at go
    · exact from_ lines _ (push prior d _) go
    · contradiction
  · cases ok; exact prior
termination_by lines.size - i

theorem loaded (ok : read lines = .ok s) : Frozen s ∧ Coherent s :=
  from_ (c:={}) lines 0 ⟨rfl, by simp [Coherent]⟩ ok

theorem file (read_ : Returned (load path) u c v) : Frozen c ∧ Coherent c := by
  cases path with
  | none => cases (Returned.given.mp read_).1; exact ⟨rfl,by simp [Coherent]⟩
  | some f =>
    obtain ⟨_,_,_,ok⟩ := Returned.then_.mp read_
    exact loaded (Returned.lifted.mp ok).1

end ViveProofs.Packages.Codec.Memo
