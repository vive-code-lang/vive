-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Nominal
import ViveProofs.CoreSyntax.Header.Fields

/-! Order of groups, selections and method slots in physical declarations. -/
namespace ViveProofs.CoreSyntax.Physical.Nominal
open Vive.Source (RecordMembers memberName)
open Vive.Source.RecordMembers (bare isMarker)
open Vive.Frontend.RecordSource (methodFields)

private theorem finalBare (name : String) (first : Bool) :
    (bare name true || bare name false && !first) = bare name first := by
  cases first
  · simp only [bare]
    generalize Vive.Identifier.valid (memberName name) true = x
    generalize (name != "derive") = y
    cases x <;> cases y <;> simp
  · simp

/-- A default completes a trailing group exactly as its explicit annotation
    would. The previous words determine whether a marker denotes a field. -/
theorem defaultGroup (prior : List String) (first : Bool) :
    RecordMembers.defaultGroup ty first (prior ++ [last]) = prior ++
      [if bare last (prior.foldl (fun a n => !bare n a) first) then last ++ ":" ++ ty else last] := by
  simp only [RecordMembers.defaultGroup,List.getLast?_concat,List.dropLast_concat,finalBare]
  split <;> rfl

def groups (flags names : List String) : List String → Option (List String)
  | [] => if names.isEmpty then some [] else none
  | x :: xs =>
    if bare x names.isEmpty then groups flags (x :: names) xs
    else if isMarker x then
      if names.isEmpty then (groups (x :: flags) [] xs).map (x :: ·) else none
    else do
      let ty ← (x.splitOn ":")[1]?
      let rest ← groups [] [] xs
      let before := names.reverse.flatMap fun n => (memberName n ++ ":" ++ ty) :: flags.reverse
      return before ++ x :: rest

private theorem typeField (x : String) :
    (Vive.Source.slotField? x false).bind Prod.snd = (x.splitOn ":")[1]? := by
  rw [Header.slotField]
  change _ = (Vive.Source.splitFields x ':')[1]?
  cases Vive.Source.splitFields x ':' with
  | nil => rfl
  | cons _ xs => cases xs <;> rfl

private theorem readGroups (ws : List String) (flags names rev : List String) :
    RecordMembers.expand.read flags names ws rev = (groups flags names ws).map (rev.reverse ++ ·) := by
  induction ws generalizing flags names rev with
  | nil => simp [RecordMembers.expand.read,groups]
  | cons x ws ih =>
    rw [RecordMembers.expand.read,groups]
    split
    · exact ih ..
    split
    · split
      · simp [ih,Option.map_map,Function.comp_def]
      · rfl
    · rw [typeField]
      cases a : (x.splitOn ":")[1]? <;> cases b : groups [] [] ws <;>
        simp [a,b,ih,List.reverse_flatMap,Function.comp_def,List.append_assoc]

theorem groups_order (flags names ws : List String) : RecordMembers.expand flags names ws = groups flags names ws := by
  simp [RecordMembers.expand,readGroups]

section
attribute [local irreducible] memberName

def fieldChoices : List String → Option (String × List String) → Option (List String × List (String × String))
  | [], none => some ([], [])
  | child :: "(" :: rest, none => fieldChoices rest (some (child,[]))
  | ")" :: ty :: rest, some (child,keys) => do
    guard (!keys.isEmpty && ty.startsWith ":")
    let (fields,paths) ← fieldChoices rest none
    let child := memberName child
    return ((child ++ ty) :: fields,keys.reverse.map (memberName ·,child) ++ paths)
  | key :: rest, some (child,keys) => do
    guard (Vive.Identifier.valid (memberName key) true || (key == "*" && keys.isEmpty && rest.head? == some ")"))
    fieldChoices rest (some (child,key::keys))
  | word :: rest, none => do
    let (fields,paths) ← fieldChoices rest none
    return (word :: fields,paths)
  | [], some _ => none

private theorem readSelected (ws state fields paths) :
    RecordMembers.collectSelections.read ws state fields paths =
      (fieldChoices ws state).map (fun (fs,ps) => (fields.reverse ++ fs,paths.reverse ++ ps)) := by
  induction ws, state, fields, paths using Vive.Source.RecordMembers.collectSelections.read.induct with
  | case1 => simp [RecordMembers.collectSelections.read,fieldChoices]
  | case2 _ _ _ _ ih => rw [RecordMembers.collectSelections.read,fieldChoices]; exact ih
  | case3 ty rest child keys fields paths ih =>
    rw [RecordMembers.collectSelections.read,fieldChoices]
    simp only [guard]
    split
    · cases h : fieldChoices rest none <;> simp [ih,h,List.map_reverse,List.append_assoc]
    · rfl
  | case4 key rest child keys fields paths keep ih =>
    rw [RecordMembers.collectSelections.read,fieldChoices] <;> try assumption
    simp only [guard]
    split
    · simp [ih]
    · rfl
  | case5 word rest fields paths keep ih =>
    rw [RecordMembers.collectSelections.read,fieldChoices] <;> try assumption
    cases h : fieldChoices rest none <;> simp [ih,h,List.append_assoc]
  | case6 => rfl

theorem selection_order (ws state) : RecordMembers.collectSelections ws state = fieldChoices ws state := by
  simp [RecordMembers.collectSelections,readSelected]

end

def modes : List String → List (Bool × String)
  | "edit" :: field :: rest => (true,field) :: modes rest
  | field :: rest => (false,field) :: modes rest
  | [] => []

private theorem readModes (ws rev) : methodFields.read ws rev = rev.reverse ++ modes ws := by
  induction ws, rev using Vive.Frontend.RecordSource.methodFields.read.induct with
  | case1 _ _ _ ih => simp [methodFields.read,modes,ih]
  | case2 _ _ _ plain ih =>
    rw [methodFields.read,modes] <;> try assumption
    simp [ih]
  | case3 => simp [methodFields.read,modes]

theorem modes_order (ws) : methodFields ws = modes ws := readModes ws []

end ViveProofs.CoreSyntax.Physical.Nominal
