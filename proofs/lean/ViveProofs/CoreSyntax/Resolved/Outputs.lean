-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Resolved.Results
import ViveProofs.CoreSyntax.Frame.Selection

/-! An exit mentions distinct known formals. Removing the vacant ones
    gives exactly the ordered live names returned by the resolver. -/

namespace ViveProofs.CoreSyntax.Resolved
open Vive.Core
open Vive.Source (Exit)
open Vive.Frontend.Header (Resolve exitNames)
open CoreSyntax.Header (bind_iff)

def Mention (resolve : Resolve) (params : List String) (args : List Slot)
    (token name : String) (live : Bool) : Prop :=
  ∃ kind arg, ResultToken token name kind ∧ args.find? (·.name == name) = some arg ∧
    Occupied resolve params kind arg live

abbrev Places := List (String × Bool)

inductive Mentions (resolve : Resolve) (params : List String) (args : List Slot) :
    List String → Places → Prop where
  | nil : Mentions resolve params args [] []
  | grant (marker : token.startsWith "@") (rest : Mentions resolve params args tokens slots) :
      Mentions resolve params args (token :: tokens) slots
  | slot (plain : token.startsWith "@" = false)
      (specified : Mention resolve params args token name live)
      (once : name ∉ slots.map Prod.fst) (rest : Mentions resolve params args tokens slots) :
      Mentions resolve params args (token :: tokens) ((name,live) :: slots)

theorem Mentions.occurs (mentions : Mentions resolve params args tokens slots)
    (member : token ∈ tokens) (plain : token.startsWith "@" = false) :
    ∃ name live, (name,live) ∈ slots ∧ Mention resolve params args token name live := by
  induction mentions with
  | nil => cases member
  | grant cap _ ih =>
    rcases List.mem_cons.mp member with rfl | h
    · simp [plain] at cap
    · exact ih h
  | slot _ item _ _ ih =>
    rcases List.mem_cons.mp member with rfl | h
    · exact ⟨_,_,.head _,item⟩
    · obtain ⟨n,b,found,meaning⟩ := ih h
      exact ⟨n,b,.tail _ found,meaning⟩

def published (slots : Places) := slots.filterMap fun (n,live) => if live then some n else none

def inherited (args : List Slot) (exit : Exit) :=
  if exit.inheritEntry then (args.filter (·.live)).map (·.name) else []

theorem inherited_iff : name ∈ inherited args exit ↔
    exit.inheritEntry ∧ ∃ s ∈ args, s.live ∧ s.name = name := by
  cases h : exit.inheritEntry <;> simp [inherited,h,and_assoc]

private theorem inherited_sublist (args : List Slot) (exit : Exit) :
    (inherited args exit).Sublist (args.map (·.name)) := by
  unfold inherited
  split
  · exact List.filter_sublist.map _
  · exact List.nil_sublist _

/-- An inherited prefix keeps live inputs in order. Written clauses
    can mention only other slots, even when marking them vacant. -/
def Outputs (resolve : Resolve) (params : List String) (args : List Slot)
    (exit : Exit) (live : List String) : Prop :=
  let kept := inherited args exit
  ∃ slots, Mentions resolve params args exit.fields slots ∧ kept.Nodup ∧
    (∀ n ∈ slots.map Prod.fst, n ∉ kept) ∧ kept ++ published slots = live

def findArg (args : List Slot) (name : String) := args.find? (·.name == name)

private theorem reserved (unique : (args.map (·.name)).Nodup)
    (found : args.find? (·.name == name) = some arg) :
    (exit.inheritEntry && arg.live) = true ↔ name ∈ inherited args exit := by
  rw [Bool.and_eq_true,inherited_iff]
  apply and_congr_right
  intro _
  obtain ⟨mem,key⟩ := (Schemas.find (fun a : Slot => a.name) unique).mp found
  exact ⟨fun b => ⟨arg,mem,b,key⟩,fun ⟨a,m,live,k⟩ =>
    (Schemas.projected unique m mem (k.trans key.symm)) ▸ live⟩

private theorem grant_step (marker : token.startsWith "@") :
    exitNames.collect resolve params (findArg args) exit (token :: more) seen acc =
      exitNames.collect resolve params (findArg args) exit more seen acc := by
  rw [Vive.Frontend.Header.exitNames.collect.eq_2, if_pos marker]

private theorem step_iff (unique : (args.map (·.name)).Nodup) (plain : token.startsWith "@" = false) :
    exitNames.collect resolve params (findArg args) exit (token :: more) seen acc = .ok out ↔
      ∃ name live, Mention resolve params args token name live ∧ ¬ (name ∈ seen ∨ name ∈ inherited args exit) ∧
        exitNames.collect resolve params (findArg args) exit more (seen.insert name) (if live then name :: acc else acc) = .ok out := by
  rw [Vive.Frontend.Header.exitNames.collect.eq_2, if_neg (by simp [plain])]
  simp only [findArg, Std.HashSet.containsThenInsert_fst, Std.HashSet.containsThenInsert_snd, Bool.or_eq_true, ← Std.HashSet.mem_iff_contains]
  constructor
  · intro read
    obtain ⟨⟨name,kind⟩,tokenShape,after⟩ := Result.bind_ok read
    cases found : args.find? (·.name == name) with
    | none => simp [found, throw] at after
    | some arg =>
      simp only [found,reserved unique found] at after
      by_cases fresh : name ∈ seen ∨ name ∈ inherited args exit
      · simp [fresh, throw, bind, Except.bind] at after
      simp only [if_neg fresh, pure_bind] at after
      obtain ⟨live,agrees,rest⟩ := Result.bind_ok after
      exact ⟨name,live,⟨kind,arg,exitSlot_iff.mp tokenShape,found,liveOnExit_iff.mp agrees⟩,fresh,rest⟩
  · rintro ⟨name,live,⟨kind,arg,tokenShape,found,agrees⟩,fresh,rest⟩
    simp only [exitSlot_iff.mpr tokenShape,found,reserved unique found,if_neg fresh, liveOnExit_iff.mpr agrees, bind, Except.bind, pure, Except.pure, rest]

private def Fresh (kept : List String) (seen : Std.HashSet String) (slots : Places) := ∀ n ∈ slots.map Prod.fst, ¬ (n ∈ seen ∨ n ∈ kept)

private theorem fresh_cons :
    (¬ (name ∈ seen ∨ name ∈ kept) ∧ Fresh kept (seen.insert name) slots) ↔
      (name ∉ slots.map Prod.fst ∧ Fresh kept seen ((name,live) :: slots)) := by
  simp only [Fresh, List.map_cons, List.forall_mem_cons]
  simp only [Std.HashSet.mem_insert,beq_iff_eq,or_assoc,not_or]
  constructor
  · rintro ⟨fresh,rest⟩
    exact ⟨fun at_ => (rest name at_).1 rfl, fresh, fun n mem => (rest n mem).2⟩
  · rintro ⟨once,fresh,rest⟩
    exact ⟨fresh,fun n mem => ⟨fun same => once (same ▸ mem),rest n mem⟩⟩

private theorem published_cons (slots : Places) (acc : List String) (name : String) (live : Bool) :
    acc.reverse ++ published ((name,live) :: slots) =
      (if live then name :: acc else acc).reverse ++ published slots := by
  cases live <;> simp [published]

private theorem collect_sound (unique : (args.map (·.name)).Nodup) (read : exitNames.collect resolve params (findArg args) exit tokens seen acc = .ok out) :
    ∃ slots, Mentions resolve params args tokens slots ∧ Fresh (inherited args exit) seen slots ∧
      acc.reverse ++ published slots = out := by
  induction tokens generalizing seen acc with
  | nil =>
    cases read
    exact ⟨[],.nil,by simp [Fresh],by simp [published]⟩
  | cons token more ih =>
    cases grant : token.startsWith "@"
    · obtain ⟨n,live,h,fresh,tail⟩ := (step_iff unique grant).mp read
      obtain ⟨slots,rest,new_,out⟩ := ih tail
      obtain ⟨once,unseen⟩ := (fresh_cons (live := live)).mp ⟨fresh,new_⟩
      exact ⟨_,.slot grant h once rest,unseen,(published_cons ..).trans out⟩
    · rw [grant_step grant] at read
      obtain ⟨_,m,tail⟩ := ih read
      exact ⟨_,.grant grant m,tail⟩

private theorem Mentions.collect (mentions : Mentions resolve params args tokens slots)
    (unique : (args.map (·.name)).Nodup) (fresh : Fresh (inherited args exit) seen slots) :
    exitNames.collect resolve params (findArg args) exit tokens seen acc = .ok (acc.reverse ++ published slots) := by
  induction mentions generalizing seen acc with
  | nil => simp [exitNames.collect, published, pure, Except.pure]
  | grant marker _ ih => rw [grant_step marker]; exact ih fresh
  | slot plain specified once _ ih =>
    obtain ⟨available,tail⟩ := fresh_cons.mpr ⟨once,fresh⟩
    rw [published_cons]
    exact (step_iff unique plain).mpr ⟨_,_,specified,available,ih tail⟩

private theorem inherited_prefix (args : List Slot) (exit : Exit) (suffix : List String) :
    (if exit.inheritEntry then args.foldr (fun s ns => if s.live then s.name :: ns else ns) suffix
      else suffix) = inherited args exit ++ suffix := by
  unfold inherited
  split
  · induction args with
    | nil => rfl
    | cons a xs ih => cases b : a.live <;> simp [b,ih]
  · rfl

theorem exitNames_iff (unique : (args.map (·.name)).Nodup) :
    exitNames resolve params (findArg args) args exit = .ok names ↔
    Outputs resolve params args exit names := by
  simp only [exitNames,bind_iff,pure,Except.pure,Except.ok.injEq,inherited_prefix]
  constructor
  · rintro ⟨_,read,end_⟩
    obtain ⟨slots,m,new_,rfl⟩ := collect_sound unique read
    exact ⟨slots,m,List.Pairwise.sublist (inherited_sublist args exit) unique,by simpa [Fresh] using new_,end_⟩
  · rintro ⟨slots,m,_,unseen,rfl⟩
    exact ⟨published slots,m.collect (acc:=[]) unique (by simpa [Fresh] using unseen),rfl⟩

end ViveProofs.CoreSyntax.Resolved
