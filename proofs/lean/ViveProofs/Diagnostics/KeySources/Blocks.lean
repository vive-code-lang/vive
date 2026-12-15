-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.KeySources.Recipe

/-! Each structural traversal emits the specified tokens and numbered source sites in block order. -/
namespace ViveProofs.Diagnostics.KeySources
open Vive.Core

abbrev Block := String × List (List String)

def issue (name : String) (pc : Nat) (words : List String) : Line :=
  { location := s!"{name}:{pc + 1}", content := .text words,
    resolvedCall := if words.head? == some "call" then some [] else none }

def rows (name : String) (start : Nat) (words : List (List String)) :=
  (words.zipIdx start).map fun (tokens,i) => issue name i tokens

private def push (name : String) (body : Array Line) (words : List String) := body.push (issue name body.size words)

private theorem appended (name : String) (start : Nat) (left right : List (List String)) :
    rows name start (left ++ right) = rows name start left ++ rows name (start+left.length) right := by
  simp [rows,List.zipIdx_append]

private theorem lines (name : String) (words : List (List String)) (body : Array Line) :
    (words.foldl (push name) body).toList = body.toList ++ rows name body.size words := by
  induction words generalizing body with
  | nil => simp [rows]
  | cons x xs ih => simp [push,rows,List.zipIdx_cons,ih]

private abbrev State := MProd (Array Line) (List (String × Nat))

private def insert (name : String) (s : State) (block : Block) : State :=
  ⟨block.2.foldl (push name) s.1,s.2 ++ [(block.1,s.1.size)]⟩

private theorem installed (name : String) (blocks : List Block) (s : State) :
    (blocks.foldl (insert name) s).1.toList = s.1.toList ++ rows name s.1.size (blocks.flatMap Prod.snd) := by
  induction blocks generalizing s with
  | nil => simp [rows]
  | cons block xs ih =>
    have before : (insert name s block).1.toList = _ := lines name block.2 s.1
    have size := congrArg List.length before
    simp only [Array.length_toList,List.length_append,rows,List.length_map,List.length_zipIdx] at size
    rw [List.foldl_cons,ih,before,size,List.flatMap_cons,appended,List.append_assoc]

theorem assembled (name origin kind ty dstName locals) (blocks : List Block) :
    (Keys.fromBlocks name origin kind ty dstName locals blocks).body.toList = rows name 0 (blocks.flatMap Prod.snd) := by
  simp only [Keys.fromBlocks,Id.run,pure_bind,List.forIn_pure_yield_eq_foldl]
  exact installed name blocks ⟨#[],[]⟩

theorem atPC {i : Nat} (hit : (Keys.fromBlocks name origin kind ty dstName locals blocks).body[i]? = some line) :
    ∃ words, (blocks.flatMap Prod.snd)[i]? = some words ∧ line = issue name i words := by
  rw [←Array.getElem?_toList,assembled,rows,List.getElem?_map] at hit
  obtain ⟨⟨words,pos⟩,read,rfl⟩ := Option.map_eq_some'.mp hit
  rw [List.getElem?_zipIdx] at read
  obtain ⟨_,raw,eq⟩ := Option.map_eq_some'.mp read
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨_,raw,by simp⟩

/-- It suffices to check the initial instructions, each field and the return. -/
theorem record_words {test : List String → Bool} (start : initial.all test)
    (xs : List α) (field : α → List (List String)) (each : ∀ x, (field x).all test)
    (done : test ["return","ok"]) :
    (([("entry",initial ++ xs.flatMap field),("done",[["return","ok"]])] : List Block).flatMap Prod.snd).all test := by
  simp [start,each,done]

end ViveProofs.Diagnostics.KeySources
