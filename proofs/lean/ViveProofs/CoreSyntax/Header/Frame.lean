-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Typed
import ViveProofs.Text.Prefix

/-! C-LEX-001. The entry and both ordinary exits of a physical
    procedure are read in declaration order. The proof covers the header
    tokens before resolution of type names, frame groups and grants. -/

namespace ViveProofs.CoreSyntax.Header
open Vive.Source

/-- The val marker belongs to the next field. It cannot be the last
    token or repeat. Slot names such as val:word remain whole tokens. -/
inductive Entry : List String → List Field → Prop
  | nil : Entry [] []
  | ordinary (plain : token ≠ "val") (head : EntryItem token .place item)
      (tail : Entry tokens items) : Entry (token :: tokens) (item :: items)
  | value (plain : token ≠ "val") (head : EntryItem token .value item)
      (tail : Entry tokens items) : Entry ("val" :: token :: tokens) (item :: items)

open Signature (readFields SlotPrefix)

private theorem value_step :
    readFields false none ("val" :: rest) steps = readFields false (some .value) rest steps := by
  rw [readFields]; rfl

private theorem plain_step (plain : token ≠ "val") :
    readFields false mode (token :: rest) steps = (do
      let f ← Signature.field token (mode.getD .place)
      readFields false none rest (.declared f steps)) := by
  rw [readFields]
  simp only [Bool.false_eq_true,↓reduceIte,beq_iff_eq,plain,Bool.not_false,Bool.true_or,Bool.false_and]
  cases Signature.field token (mode.getD .place) <;> rfl

private theorem Entry.run (h : Entry tokens items) (steps : SlotPrefix) :
    readFields false none tokens steps = steps.complete items := by
  induction h generalizing steps with
  | nil => rw [readFields]; rfl
  | ordinary plain head _ ih =>
    rw [plain_step plain]
    simp [field_iff.mpr head,ih,SlotPrefix.complete,bind,Except.bind]
  | value plain head _ ih =>
    rw [value_step,plain_step plain]
    simp [field_iff.mpr head,ih,SlotPrefix.complete,bind,Except.bind]

theorem Entry.read (h : Entry tokens items) : Signature.fields tokens = .ok items := h.run .empty

private theorem readPlain_sound (read : readFields false none tokens steps = .ok out) :
    ∃ items, Entry tokens items ∧ steps.complete items = .ok out := by
  cases tokens with
  | nil => rw [readFields] at read; exact ⟨_,.nil,read⟩
  | cons token rest =>
    by_cases val_ : token = "val"
    · subst token
      rw [value_step] at read
      cases rest with
      | nil => rw [readFields] at read; contradiction
      | cons token rest =>
        have plain : token ≠ "val" := by rintro rfl; rw [readFields] at read; contradiction
        rw [plain_step plain] at read
        obtain ⟨_,head,rest⟩ := bind_iff.mp read
        obtain ⟨_,tail,done⟩ := readPlain_sound rest
        exact ⟨_,.value plain (field_iff.mp head) tail,done⟩
    · rw [plain_step val_] at read
      obtain ⟨_,head,rest⟩ := bind_iff.mp read
      obtain ⟨_,tail,done⟩ := readPlain_sound rest
      exact ⟨_,.ordinary val_ (field_iff.mp head) tail,done⟩
termination_by tokens.length

theorem fields_iff : Signature.fields tokens = .ok items ↔ Entry tokens items := by
  refine ⟨?_,Entry.read⟩
  intro read
  obtain ⟨_,entry,eq⟩ := readPlain_sound read
  cases eq
  exact entry

def authority? (words : List String) : Option Bool :=
  match words.getLast? with
  | some "!{spawn}" => some true
  | some "!{}" => some false
  | _ => none

def refusal (words : List String) := if (authority? words).isSome then words.dropLast else words

def authorityWords : Option Bool → List String
  | none => []
  | some true => ["!{spawn}"]
  | some false => ["!{}"]

theorem splitSpawn_eq : Vive.Source.splitSpawn ws = (authority? ws,refusal ws) := rfl

theorem suffix (ws : List String) : refusal ws ++ authorityWords (authority? ws) = ws := by
  cases last : ws.getLast? with
  | none => simp [refusal,authority?,authorityWords,last]
  | some w =>
    obtain ⟨xs,rfl⟩ := List.getLast?_eq_some_iff.mp last
    by_cases grant : w = "!{spawn}" <;> by_cases empty : w = "!{}" <;>
      simp [refusal,authority?,authorityWords,grant,empty]

def GroupPath (w : String) :=
  ∃ n parts, w = "%" ++ n ∧ Text.Delimited '.' n.toList parts ∧ ∀ s ∈ parts, Header.Name s

theorem path_iff : Vive.Source.framePath w ↔ GroupPath w := by
  simp only [Vive.Source.framePath,Bool.and_eq_true,List.all_eq_true,Grammar.Lexical.name_iff]
  constructor
  · rintro ⟨mark,ids⟩
    refine ⟨w.drop 1,_,?_,(Text.splitOn_iff ..).mp rfl,ids⟩
    obtain ⟨cs,eq⟩ := (Text.startsWith_iff ..).mp mark
    apply String.ext
    rw [String.data_append,Text.drop_eq,show w.data = '%' :: cs from eq]
    rfl
  · rintro ⟨n,parts,rfl,d,ids⟩
    have tail : ("%" ++ n).drop 1 = n := by
      apply String.ext; rw [Text.drop_eq,String.data_append]; rfl
    refine ⟨(Text.startsWith_iff ..).mpr ⟨_,String.data_append ..⟩,?_⟩
    rw [tail,show Vive.Source.splitFields n '.' = _ from (Text.splitOn_iff ..).mpr d]
    exact ids

def FramePaths (s : Signature) :=
  (∀ w, Field.group w ∈ s.entry → GroupPath w) ∧
  ∀ w ∈ s.ok.fields ++ s.err.fields, hasMarker w '%' → GroupPath w

theorem paths_iff : s.badFrame? = none ↔ FramePaths s := by
  have absent {a b : Option String} : (a <|> b) = none ↔ a = none ∧ b = none := by
    cases a <;> simp
  simp only [Signature.badFrame?,absent,List.findSome?_eq_none_iff,List.find?_eq_none]
  constructor
  · rintro ⟨entry,yes,no⟩
    refine ⟨fun w mem => path_iff.mp ?_,fun w m mark => path_iff.mp ?_⟩
    · simpa using entry _ mem
    · simpa [mark] using (List.mem_append.mp m).elim (yes _) (no _)
  · rintro ⟨entry,rest⟩
    have exit_ w (m : w ∈ s.ok.fields ++ s.err.fields) :
        ¬ (hasMarker w '%' && !framePath w) := by
      by_cases h : hasMarker w '%'
      · simp [path_iff.mpr (rest _ m h)]
      · simp [h]
    refine ⟨fun x mem => ?_,fun w m => exit_ w (List.mem_append_left _ m),fun w m => exit_ w (List.mem_append_right _ m)⟩
    cases x with
    | slot | capability => rfl
    | group w => simp [path_iff.mpr (entry w mem)]

theorem spelled_iff : Signature.spelled f = .ok g ↔ FramePaths f ∧ f = g := by
  unfold Signature.spelled
  cases h : f.badFrame? <;> simp [←paths_iff,h]

/-- The grammar fixes the whole sequence, including order and mode.
    A clause must have content even when it denotes an empty list. -/
inductive Frame : List String → Signature → Prop
  | frame (noOk : "ok" ∉ raw) (noErr : "err" ∉ yes)
      (names : Contents raw tokens) (places : Entry tokens items)
      (success : ExitClause yes ok) (failure : ExitClause (refusal no) err)
      (paths : FramePaths {entry := items,ok,err}) :
      Frame ("in" :: (raw ++ "ok" :: (yes ++ "err" :: no))) {entry := items, ok, err, spawn? := authority? no}
  | grouped (noClose : ")" ∉ raw) (noErr : "err" ∉ yes)
      (places : GroupedEntry raw formals)
      (success : ExitClause yes ok) (failure : ExitClause (refusal no) err)
      (paths : FramePaths {entry := formals,ok,err}) :
      Frame ("(" :: (raw ++ ")" :: "ok" :: (yes ++ "err" :: no))) {entry := formals, ok, err, spawn? := authority? no}

theorem Frame.read (h : Frame words f) : Signature.parse words = .ok f := by
  cases h with
  | @frame raw yes tokens items ok no err noOk noErr names places success failure paths =>
    have a := splitClause_iff.mpr (show Split "ok" (raw ++ "ok" :: (yes ++ "err" :: no)) raw _ from ⟨rfl, noOk⟩)
    have b := splitClause_iff.mpr (show Split "err" (yes ++ "err" :: no) yes no from ⟨rfl, noErr⟩)
    simp [Signature.parse,splitSpawn_eq, Signature.readEntry, authority?, a, b, items_iff.mpr names, places.read,
      exit_iff.mpr success, bind, Except.bind, pure, Except.pure]
    change (Signature.exit (refusal no) >>= fun e => Signature.spelled ({entry := items,ok,err := e,spawn? := authority? no} : Signature)) = _
    rw [exit_iff.mpr failure]; exact spelled_iff.mpr ⟨paths,rfl⟩
  | @grouped raw yes formals ok no err noClose noErr places success failure paths =>
    have a := splitClause_iff.mpr (show Split ")" (raw ++ ")" :: "ok" :: (yes ++ "err" :: no)) raw _ from ⟨rfl,noClose⟩)
    have b := splitClause_iff.mpr (show Split "err" (yes ++ "err" :: no) yes no from ⟨rfl,noErr⟩)
    simp [Signature.parse,splitSpawn_eq, Signature.readEntry, authority?, a, b, grouped_iff.mpr places,
      exit_iff.mpr success, bind, Except.bind, pure, Except.pure]
    change (Signature.exit (refusal no) >>= fun e => Signature.spelled ({entry := formals,ok,err := e,spawn? := authority? no} : Signature)) = _
    rw [exit_iff.mpr failure]; exact spelled_iff.mpr ⟨paths,rfl⟩

theorem signature_iff : Signature.parse words = .ok f ↔ Frame words f := by
  refine ⟨?_,Frame.read⟩
  intro read
  simp only [Signature.parse,splitSpawn_eq,bind_iff,spelled_iff] at read
  obtain ⟨⟨args,rest⟩,entry,⟨yes,no⟩,exits,_,ok,_,err,paths,rfl⟩ := read
  obtain ⟨rfl,last⟩ := splitClause_iff.mp exits
  unfold Signature.readEntry at entry
  split at entry
  · simp only [bind_iff,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at entry
    obtain ⟨⟨raw,tail⟩,cut,_,names,_,slots,rfl,rfl⟩ := entry
    obtain ⟨rfl,first⟩ := splitClause_iff.mp cut
    exact .frame first last (items_iff.mp names) (fields_iff.mp slots) (exit_iff.mp ok) (exit_iff.mp err) paths
  · obtain ⟨⟨raw,tail⟩,cut,done⟩ := bind_iff.mp entry
    dsimp only at done
    split at done
    · simp only [bind_iff,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at done
      obtain ⟨_,slots,rfl,rfl⟩ := done
      obtain ⟨rfl,first⟩ := splitClause_iff.mp cut
      exact .grouped first last (grouped_iff.mp slots) (exit_iff.mp ok) (exit_iff.mp err) paths
    · contradiction
  · contradiction

theorem EntryItem.slot (h : EntryItem token value (.slot f)) : Name f.name ∧ f.mode = value := by
  generalize e : Field.slot f = item at h
  cases h with
  | capability _ | group _ => cases e
  | bare valid => cases e; exact ⟨valid,rfl⟩
  | typed _ valid _ =>
    unfold Header.typed at e
    split at e <;> cases e <;> exact ⟨valid,rfl⟩

theorem EntryItem.value (h : EntryItem token .value item) :
    ∃ f, item = .slot f ∧ f.byValue = true := by
  cases h with
  | bare _ => exact ⟨_,rfl,rfl⟩
  | typed _ _ _ =>
    unfold Header.typed
    split <;> exact ⟨_,rfl,rfl⟩

theorem Entry.names (h : Entry tokens items) (member : Field.slot f ∈ items) : Name f.name := by
  induction h with
  | nil => cases member
  | ordinary _ head _ ih | value _ head _ ih =>
    rcases List.mem_cons.mp member with rfl | after
    · exact head.slot.1
    · exact ih after

theorem TypedEntry.names (h : TypedEntry mode words slots) (member : Field.slot f ∈ slots) : Name f.name := by
  induction h with
  | done => cases member
  | marked _ _ ih => exact ih member
  | share _ name _ ih =>
    rcases List.mem_cons.mp member with eq | after
    · cases eq; exact name.1
    · exact ih after
  | typed _ slot _ _ ih =>
    rcases List.mem_cons.mp member with rfl | after
    · exact slot.slot.1
    · exact ih after

theorem Frame.names (h : Frame words sig) (member : f ∈ sig.formals) : Name f.name := by
  obtain ⟨field,here,result⟩ := List.mem_filterMap.mp member
  cases field <;> cases result
  cases h with
  | frame _ _ _ entry => exact entry.names here
  | grouped _ _ entry => exact entry.slots.names here

end ViveProofs.CoreSyntax.Header
