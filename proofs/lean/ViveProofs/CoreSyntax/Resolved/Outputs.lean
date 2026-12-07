-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Resolved.Results

/-! An exit mentions distinct known formals. Removing the vacant ones
    gives exactly the ordered live names returned by the resolver. -/

namespace ViveProofs.CoreSyntax.Resolved
open Vive.Core
open Vive.Source (Exit)
open Vive.Frontend.Header (Resolve exitNames liveOnExit exitSlot)
open CoreSyntax.Header (bind_iff)

def Mention (resolve : Resolve) (params : List String) (args : List Slot)
    (exit : Exit) (token name : String) (live : Bool) : Prop :=
  ∃ kind arg, ResultToken token name kind ∧ args.find? (·.name == name) = some arg ∧
    Occupied resolve params exit token kind arg live

abbrev Places := List (String × Bool)

inductive Mentions (resolve : Resolve) (params : List String) (args : List Slot) (exit : Exit) :
    List String → Places → Prop where
  | nil : Mentions resolve params args exit [] []
  | grant (marker : token.startsWith "@") (rest : Mentions resolve params args exit tokens slots) :
      Mentions resolve params args exit (token :: tokens) slots
  | slot (plain : token.startsWith "@" = false)
      (specified : Mention resolve params args exit token name live)
      (once : name ∉ slots.map Prod.fst) (rest : Mentions resolve params args exit tokens slots) :
      Mentions resolve params args exit (token :: tokens) ((name,live) :: slots)

theorem Mentions.member (h : Mentions r ps args e ws places) (m : w ∈ ws) (off : ¬w.startsWith "@") :
    ∃ n live, Mention r ps args e w n live := by
  induction h with
  | nil => contradiction
  | grant sign _ ih =>
    rcases List.mem_cons.mp m with rfl | hit
    · contradiction
    · exact ih hit
  | slot _ found _ _ ih =>
    rcases List.mem_cons.mp m with rfl | hit
    · exact ⟨_,_,found⟩
    · exact ih hit

def published (slots : Places) := slots.filterMap fun (n,live) => if live then some n else none

/-- An exit's inherited and authored words fix its live result positions. -/
def Outputs (resolve : Resolve) (params : List String) (args : List Slot)
    (entry : List Vive.Source.Field) (exit : Exit) (live : List String) : Prop :=
  ∃ slots, Mentions resolve params args exit (exit.tokens entry) slots ∧ published slots = live

def findArg (args : List Slot) (name : String) := args.find? (·.name == name)

private theorem grant_step (marker : token.startsWith "@") :
    exitNames.collect resolve params (findArg args) exit (token :: more) seen acc =
      exitNames.collect resolve params (findArg args) exit more seen acc := by
  rw [Vive.Frontend.Header.exitNames.collect.eq_2, if_pos marker]
  cases exitNames.collect resolve params (findArg args) exit more seen acc <;> rfl

private theorem step_iff (plain : token.startsWith "@" = false) :
    exitNames.collect resolve params (findArg args) exit (token :: more) seen acc = .ok out ↔
      ∃ name live, Mention resolve params args exit token name live ∧ name ∉ seen ∧
        exitNames.collect resolve params (findArg args) exit more (seen.insert name) (if live then name :: acc else acc) = .ok out := by
  rw [Vive.Frontend.Header.exitNames.collect.eq_2, if_neg (by simp [plain])]
  simp only [findArg, Std.HashSet.containsThenInsert_fst, Std.HashSet.containsThenInsert_snd, ← Std.HashSet.mem_iff_contains]
  constructor
  · intro read
    simp only [pure_bind] at read
    obtain ⟨⟨name,kind⟩,tokenShape,after⟩ := Result.bind_ok read
    cases found : args.find? (·.name == name) with
    | none => simp [found, throw] at after
    | some arg =>
      by_cases fresh : name ∈ seen
      · simp [found, fresh, throw, bind, Except.bind] at after
      simp only [found, if_neg fresh, pure_bind] at after
      obtain ⟨live,agrees,rest⟩ := Result.bind_ok after
      exact ⟨name,live,⟨kind,arg,exitSlot_iff.mp tokenShape,found,liveOnExit_iff.mp agrees⟩,fresh,rest⟩
  · rintro ⟨name,live,⟨kind,arg,tokenShape,found,agrees⟩,fresh,rest⟩
    simp [exitSlot_iff.mpr tokenShape, found, fresh, liveOnExit_iff.mpr agrees, bind, Except.bind, pure, Except.pure, rest]

private def Fresh (seen : Std.HashSet String) (slots : Places) := ∀ n ∈ slots.map Prod.fst, n ∉ seen

private theorem fresh_cons :
    (name ∉ seen ∧ Fresh (seen.insert name) slots) ↔
      (name ∉ slots.map Prod.fst ∧ Fresh seen ((name,live) :: slots)) := by
  simp only [Fresh, List.map_cons, List.forall_mem_cons]
  simp only [Std.HashSet.mem_insert,beq_iff_eq,not_or]
  constructor
  · rintro ⟨fresh,rest⟩
    exact ⟨fun at_ => (rest name at_).1 rfl, fresh, fun n mem => (rest n mem).2⟩
  · rintro ⟨once,fresh,rest⟩
    exact ⟨fresh,fun n mem => ⟨fun same => once (same ▸ mem),rest n mem⟩⟩

private theorem published_cons (slots : Places) (acc : List String) (name : String) (live : Bool) :
    acc.reverse ++ published ((name,live) :: slots) =
      (if live then name :: acc else acc).reverse ++ published slots := by
  cases live <;> simp [published]

private theorem collect_sound (read : exitNames.collect resolve params (findArg args) exit tokens seen acc = .ok out) :
    ∃ slots, Mentions resolve params args exit tokens slots ∧ Fresh seen slots ∧
      acc.reverse ++ published slots = out := by
  induction tokens generalizing seen acc with
  | nil =>
    cases read
    exact ⟨[],.nil,by simp [Fresh],by simp [published]⟩
  | cons token more ih =>
    cases grant : token.startsWith "@"
    · obtain ⟨n,live,h,fresh,tail⟩ := (step_iff grant).mp read
      obtain ⟨slots,rest,new_,out⟩ := ih tail
      obtain ⟨once,unseen⟩ := (fresh_cons (live := live)).mp ⟨fresh,new_⟩
      exact ⟨_,.slot grant h once rest,unseen,(published_cons ..).trans out⟩
    · rw [grant_step grant] at read
      obtain ⟨_,m,tail⟩ := ih read
      exact ⟨_,.grant grant m,tail⟩

private theorem Mentions.collect (mentions : Mentions resolve params args exit tokens slots)
    (fresh : Fresh seen slots) :
    exitNames.collect resolve params (findArg args) exit tokens seen acc = .ok (acc.reverse ++ published slots) := by
  induction mentions generalizing seen acc with
  | nil => simp [exitNames.collect, published, pure, Except.pure]
  | grant marker _ ih => rw [grant_step marker]; exact ih fresh
  | slot plain specified once _ ih =>
    obtain ⟨available,tail⟩ := fresh_cons.mpr ⟨once,fresh⟩
    rw [published_cons]
    exact (step_iff plain).mpr ⟨_,_,specified,available,ih tail⟩

theorem exitNames_iff : exitNames resolve params (findArg args) entry exit = .ok names ↔
    Outputs resolve params args entry exit names := by
  constructor
  · intro read
    obtain ⟨slots,m,_,result⟩ := collect_sound read
    exact ⟨slots,m,result⟩
  · rintro ⟨slots,m,rfl⟩
    exact m.collect (seen := {}) (acc := []) (by simp [Fresh])

end ViveProofs.CoreSyntax.Resolved
