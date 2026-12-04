-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Declarations
import Vive.Core.Typing.Objects

namespace Vive.C.Objects
namespace Declarations

structure Group where
  key : String
  typedef : List String
  cpp : List String
  c : List String

def Group.branch (g : Group) (cpp : Bool) := if cpp then g.cpp else g.c

def Group.lines (g : Group) := ["#ifndef VV_OBJECT_" ++ g.key, "#define VV_OBJECT_" ++ g.key] ++ g.typedef ++
  ["#endif","#ifdef __cplusplus"] ++ g.cpp ++ ["#else"] ++ g.c ++ ["#endif"]

private def through (end_ : String) : List String → Option (List String × List String)
  | [] => none
  | h::t =>
    if h = end_ then some ([],t)
    else if h.trim.startsWith "#" then none
    else (through end_ t).map (fun p => (h::p.1,p.2))

private theorem through_spec (h : through stop xs = some (front,last)) : xs = front ++ stop :: last := by
  induction xs generalizing front with
  | nil => cases h
  | cons x xs ih =>
    rw [through] at h
    split at h
    · rename_i eq
      subst x
      cases h
      rfl
    split at h
    · contradiction
    obtain ⟨⟨body,tail⟩,seen,same⟩ := Option.map_eq_some'.mp h
    cases same
    rw [ih seen]
    rfl

private def groupBody (name : String) (xs : List String) : Option (Group × List String) := do
  let (decl,version :: tail) ← through "#endif" xs | none
  if version = "#ifdef __cplusplus" then
    let (cpp,mid) ← through "#else" tail
    let (c,last) ← through "#endif" mid
    return (⟨name,decl,cpp,c⟩,last)
  else none

private theorem body_spec (h : groupBody name xs = some (g,rest)) :
    name = g.key ∧ xs = g.typedef ++ ["#endif","#ifdef __cplusplus"] ++ g.cpp ++ ["#else"] ++ g.c ++ "#endif" :: rest := by
  unfold groupBody at h
  obtain ⟨⟨decl,mid⟩,seen,h⟩ := Option.bind_eq_some.mp h
  cases mid with
  | nil => cases h
  | cons version tail =>
    dsimp only at h
    split at h
    · rename_i ok
      subst version
      obtain ⟨⟨cpp,more⟩,cpp_,h⟩ := Option.bind_eq_some.mp h
      obtain ⟨⟨c,last⟩,c_,same⟩ := Option.bind_eq_some.mp h
      cases same
      refine ⟨rfl,?_⟩
      dsimp only at c_ ⊢
      rw [through_spec seen, through_spec cpp_, through_spec c_]
      simp
    · contradiction

private def start := "#ifndef VV_OBJECT_"

def group : List String → Option (Group × List String)
  | x :: y :: tail =>
    let name := x.drop start.length
    if x.startsWith start ∧ x = start ++ name ∧ y = "#define VV_OBJECT_" ++ name then groupBody name tail else none
  | _ => none

/-- The two bodies of the guarded layout declaration and the
    active C assertions come from consecutive original lines. -/
theorem group_spec (h : group xs = some (g,rest)) : xs = g.lines ++ rest := by
  cases xs with
  | nil => cases h
  | cons x xs =>
    cases xs with
    | nil => cases h
    | cons y xs =>
      rw [group] at h
      split at h
      · rename_i pair
        obtain ⟨name,rows⟩ := body_spec h
        rw [name] at pair
        unfold Group.lines
        rw [pair.2.1,pair.2.2,rows]
        simp [start]
      · contradiction

def read (g : Group) : Option Declaration := do
  let tokens ← Scalar.Lexer.tokenize (String.intercalate "\n" g.typedef)
  let (f,name) ← Parser.form tokens
  guard (f.key name == g.key)
  let layout ← Parser.geometry name false g.c
  if Parser.geometry name true g.cpp = some layout then return ⟨name,f,layout⟩ else none

def level (line : String) (depth : Nat) :=
  let s := line.trim
  if s.startsWith "#if" then depth+1 else if s.startsWith "#endif" then depth-1 else depth

private def collect (xs : List String) (depth : Nat) : Registry :=
  match xs with
  | [] => []
  | h :: tail =>
    let item := if depth = 0 then (group xs).bind (read ·.1) else none
    item.toList ++ collect tail (level h depth)

/-- Headers use the generated, newline-delimited preprocessor
    grammar. The C profile selects the branch under #else after
    #ifdef __cplusplus and supplies the named object guard. -/
def registry (headers : List String) := headers.flatMap fun source => collect (source.splitOn "\n") 0

structure Written (headers : List String) (decl : Declaration) where
  text : String
  source : text ∈ headers
  body : Group
  before : List String
  after_ : List String
  lines : text.splitOn "\n" = before ++ body.lines ++ after_
  parsed : read body = some decl

private theorem collected (got : d ∈ collect xs n) :
    ∃ body before after_, xs = before ++ Group.lines body ++ after_ ∧
      before.foldl (fun k line => level line k) n = 0 ∧ group (body.lines ++ after_) = some (body,after_) ∧ read body = some d := by
  induction xs generalizing n with
  | nil => cases got
  | cons h xs ih =>
    rw [collect,List.mem_append] at got
    rcases got with got | more
    · split at got <;> try contradiction
      obtain ⟨⟨g,rest⟩,parsed,found⟩ := Option.bind_eq_some.mp (Option.mem_toList.mp got)
      have parts := group_spec parsed
      exact ⟨g,[],rest,parts,by assumption,by rwa [←parts],found⟩
    · obtain ⟨g,b,a,eq,found⟩ := ih more
      exact ⟨g,h::b,a,by simp [eq],found⟩

/-- Every declaration, including a later declaration of the same
    name, has one contiguous group at preprocessor depth zero in
    an original header. Both assertion sections in the original
    header give the registered geometry. -/
theorem occurrence (got : d ∈ registry headers) :
    ∃ s : Written headers d, s.before.foldl (fun n line => level line n) 0 = 0 ∧
      group (s.body.lines ++ s.after_) = some (s.body,s.after_) := by
  obtain ⟨text,src,hit⟩ := List.mem_flatMap.mp got
  obtain ⟨g,b,a,eq,level_,scanned,found⟩ := collected hit
  exact ⟨⟨text,src,g,b,a,eq,found⟩,level_,scanned⟩

theorem written (got : lookup (registry headers) name = some d) : Nonempty (Written headers d) := by
  obtain ⟨s,_⟩ := occurrence (headers := headers) (List.mem_of_find?_eq_some got)
  exact ⟨s⟩

private theorem definition {g : Group} (p : read g = some d) :
    (∃ ts, Scalar.Lexer.tokenize (String.intercalate "\n" g.typedef) = some ts ∧ Parser.form ts = some (d.form,d.name)) ∧
    g.key = d.form.key d.name ∧ ∀ cpp, Parser.geometry d.name cpp (g.branch cpp) = some d.geometry := by
  unfold read at p
  obtain ⟨ts,lexed,p⟩ := Option.bind_eq_some.mp p
  obtain ⟨⟨f,name⟩,decl,p⟩ := Option.bind_eq_some.mp p
  obtain ⟨_,key,p⟩ := Option.bind_eq_some.mp p
  obtain ⟨layout,hit,eq⟩ := Option.bind_eq_some.mp p
  split at eq
  case isFalse => cases eq
  rename_i hpp
  have same : ⟨name,f,layout⟩ = d := Option.some.inj eq
  rw [←same]
  have right : f.key name = g.key := by
    unfold guard at key; split at key
    · exact eq_of_beq ‹_›
    · contradiction
  refine ⟨⟨ts,lexed,decl⟩,right.symm,?_⟩
  intro cpp
  cases cpp with
  | false => exact hit
  | true => exact hpp

theorem Written.typedef (g : Written headers d) :
    ∃ ts, Scalar.Lexer.tokenize (String.intercalate "\n" g.body.typedef) = some ts ∧
      Parser.form ts = some (d.form,d.name) :=
  (definition g.parsed).1

theorem Written.key (g : Written headers d) : g.body.key = d.form.key d.name :=
  (definition g.parsed).2.1

theorem Written.assertions (g : Written headers d) (cpp : Bool) :
    Parser.geometry d.name cpp (g.body.branch cpp) = some d.geometry :=
  (definition g.parsed).2.2 cpp

theorem Written.tests (g : Written headers d) (cpp : Bool) :
    (g.body.branch cpp).mapM (Parser.assertion d.name cpp) = some (Parser.metrics d.geometry) :=
  Parser.geometry_spec (g.assertions cpp)

end Declarations

end Vive.C.Objects
