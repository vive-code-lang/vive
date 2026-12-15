-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Declarations

namespace Vive.C.Objects
namespace Declarations

structure Group where
  key : String
  typedef : List String
  checks : List String

def Group.lines (g : Group) := ["#ifndef VV_OBJECT_" ++ g.key, "#define VV_OBJECT_" ++ g.key] ++ g.typedef ++
  ["#endif"] ++ g.checks

private theorem span_lines (p : String → Bool) (rows : List String) :
    (rows.span p).1 ++ (rows.span p).2 = rows := by
  have walk (xs rev : List String) :
      (List.span.loop p xs rev).1 ++ (List.span.loop p xs rev).2 = rev.reverse ++ xs := by
    induction xs generalizing rev with
    | nil => rfl
    | cons line rest ih => cases h : p line <;> simp [List.span.loop,h,ih]
  exact walk rows []

/-- The first directive must close the object guard. -/
private def groupBody (name : String) (xs : List String) : Option (Group × List String) := do
  let (decl,"#endif" :: tail) := xs.span (fun h => !h.trim.startsWith "#") | none
  let (checks,rest) := tail.span (·.startsWith "static_assert(")
  return (⟨name,decl,checks⟩,rest)

private theorem body_spec (h : groupBody name xs = some (g,rest)) :
    name = g.key ∧ xs = g.typedef ++ ["#endif"] ++ g.checks ++ rest := by
  unfold groupBody at h
  split at h
  · rename_i decl tail end_
    have first := span_lines (fun h => !h.trim.startsWith "#") xs
    rw [end_] at first
    cases Option.some.inj h
    simp [List.append_assoc,first.symm]
    exact (span_lines _ _).symm
  · cases h

private def start := "#ifndef VV_OBJECT_"

def group : List String → Option (Group × List String)
  | x :: y :: tail =>
    let name := x.drop start.length
    if x.startsWith start ∧ x = start ++ name ∧ y = "#define VV_OBJECT_" ++ name then groupBody name tail else none
  | _ => none

/-- The guarded typedef and its layout checks occupy consecutive original lines. -/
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

def Group.shape (g : Group) : Option (Form × String) := do
  let tokens ← Scalar.Lexer.tokenize (String.intercalate "\n" g.typedef)
  let (f,name) ← Parser.form tokens
  guard (f.key name == g.key)
  return (f,name)

def read (g : Group) : Option Declaration := do
  let (f,name) ← g.shape
  return ⟨name,f,← Parser.geometry f name g.checks⟩

def level (line : String) (depth : Nat) :=
  let s := line.trim
  if s.startsWith "#if" then depth+1 else if s.startsWith "#endif" then depth-1 else depth

/-- Each top-level declaration starts at a suffix of its original header. -/
def topLevel (lines : List String) (depth : Nat := 0) := walk lines depth []
where
  walk : List String → Nat → List (List String) → List (List String)
    | [],_,rev => rev.reverse
    | rows@(line::tail),n,rev => walk tail (level line n) (if n = 0 then rows::rev else rev)

theorem topLevel_source (hit : rest ∈ topLevel lines depth) :
    ∃ before, lines = before ++ rest ∧ before.foldl (fun n s => level s n) depth = 0 := by
  have visit (xs n rev) (found : rest ∈ topLevel.walk xs n rev) (fresh : rest ∉ rev) :
      ∃ pre, xs = pre ++ rest ∧ pre.foldl (fun n s => level s n) n = 0 := by
    induction xs generalizing n rev with
    | nil => simp [topLevel.walk,fresh] at found
    | cons line xs ih =>
      by_cases here : n = 0 ∧ rest = line::xs
      · exact ⟨[],here.2.symm,here.1⟩
      rw [topLevel.walk] at found
      obtain ⟨pre,eq,zero⟩ := ih _ _ found (by split <;> simp_all)
      exact ⟨line::pre,congrArg (line::·) eq,zero⟩
  exact visit _ _ [] hit (by simp)

def declaration? (lines : List String) := (group lines).bind (read ·.1)

def readHeader (lines : List String) : Registry := (topLevel lines).filterMap declaration?

/-- Headers use the generated, newline-delimited preprocessor
    grammar. The C profile selects the branch under #else after
    #ifdef __cplusplus and supplies the named object guard. -/
def openings (headers : List String) := headers.flatMap fun source => topLevel (source.splitOn "\n")

def registry (headers : List String) := (openings headers).filterMap declaration?

structure Written (headers : List String) (decl : Declaration) where
  text : String
  source : text ∈ headers
  body : Group
  before : List String
  after_ : List String
  lines : text.splitOn "\n" = before ++ body.lines ++ after_
  parsed : read body = some decl

/-- Every declaration, including a later declaration of the same
    name, has one contiguous group at preprocessor depth zero in
    an original header. Its checks give the registered geometry. -/
theorem occurrence (got : d ∈ registry headers) :
    ∃ s : Written headers d, s.before.foldl (fun n line => level line n) 0 = 0 ∧
      group (s.body.lines ++ s.after_) = some (s.body,s.after_) := by
  obtain ⟨xs,hit,found⟩ := List.mem_filterMap.mp got
  obtain ⟨text,src,level_⟩ := List.mem_flatMap.mp hit
  obtain ⟨before,eq,zero⟩ := topLevel_source level_
  obtain ⟨⟨g,rest⟩,parsed,read_⟩ := Option.bind_eq_some.mp found
  have body := group_spec parsed
  subst xs
  exact ⟨⟨text,src,g,before,rest,by rw [eq,List.append_assoc],read_⟩,zero,parsed⟩

theorem written (got : lookup (registry headers) name = some d) : Nonempty (Written headers d) := by
  obtain ⟨s,_⟩ := occurrence (headers := headers) (List.mem_of_find?_eq_some got)
  exact ⟨s⟩

private theorem definition {g : Group} (p : read g = some d) :
    (∃ ts, Scalar.Lexer.tokenize (String.intercalate "\n" g.typedef) = some ts ∧ Parser.form ts = some (d.form,d.name)) ∧
    g.key = d.form.key d.name ∧ Parser.geometry d.form d.name g.checks = some d.geometry := by
  obtain ⟨⟨f,name⟩,shape,p⟩ := Option.bind_eq_some.mp p
  obtain ⟨ts,lexed,shape⟩ := Option.bind_eq_some.mp shape
  obtain ⟨⟨_,_⟩,decl,shape⟩ := Option.bind_eq_some.mp shape
  obtain ⟨_,key,eq⟩ := Option.bind_eq_some.mp shape
  cases eq
  obtain ⟨layout,hit,eq⟩ := Option.bind_eq_some.mp p
  have same : ⟨name,f,layout⟩ = d := Option.some.inj eq
  rw [←same]
  have right : f.key name = g.key := by
    unfold guard at key; split at key
    · exact eq_of_beq ‹_›
    · contradiction
  exact ⟨⟨ts,lexed,decl⟩,right.symm,hit⟩

theorem Written.typedef (g : Written headers d) :
    ∃ ts, Scalar.Lexer.tokenize (String.intercalate "\n" g.body.typedef) = some ts ∧
      Parser.form ts = some (d.form,d.name) :=
  (definition g.parsed).1

theorem Written.key (g : Written headers d) : g.body.key = d.form.key d.name :=
  (definition g.parsed).2.1

theorem Written.assertions (g : Written headers d) :
    Parser.geometry d.form d.name g.body.checks = some d.geometry :=
  (definition g.parsed).2.2

theorem Written.tests (g : Written headers d) :
    g.body.checks.mapM (Parser.assertion d.name) = some (Parser.metrics d.form d.geometry) :=
  Parser.geometry_spec g.assertions

end Declarations

end Vive.C.Objects
