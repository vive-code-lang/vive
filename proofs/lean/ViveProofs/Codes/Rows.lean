-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Members
import ViveProofs.Lists

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

/-- A reader carries a valid starting index and counter through exactly the
    numbered tokens of its row or body. -/
structure Appends (raw : List String) (read : CodeGroup.Builder → Except String CodeGroup.Builder) : Prop where
  sound : ∀ {b xs n out}, Model b xs n → read b = .ok out →
    ∃ ys m, Reads xs n raw ys m ∧ Model out ys m
  complete : ∀ {b xs n ys m}, Model b xs n → Reads xs n raw ys m →
    ∃ out, read b = .ok out ∧ Model out ys m

private theorem add_member (family : String) (line : Vive.Source.Line) (tok : String) :
    Appends [tok] (CodeGroup.Builder.add family line · tok) where
  sound h pass := by
    obtain ⟨_,_,assigned,fresh,rfl⟩ := (adds_iff h).mp pass
    exact ⟨_,_,.member assigned fresh .done,h.insert fresh⟩
  complete h next := by
    cases next with
    | member assigned fresh rest =>
      cases rest
      exact ⟨_,(adds_iff h).mpr ⟨_,_,assigned,fresh,rfl⟩,h.insert fresh⟩

private theorem Appends.fold {xs : List α} (spelling : α → List String)
    (step : CodeGroup.Builder → α → Except String CodeGroup.Builder) (valid : ∀ a, Appends (spelling a) (step · a)) :
    Appends (xs.flatMap spelling) (xs.foldlM step) := by
  induction xs with
  | nil =>
    constructor
    · intro _ _ _ _ h pass
      cases pass
      exact ⟨_,_,.done,h⟩
    · intro _ _ _ _ _ start read
      cases read
      exact ⟨_,rfl,start⟩
  | cons x tail ih =>
    constructor
    · intro _ _ _ _ start pass
      rw [List.foldlM_cons] at pass
      obtain ⟨_,first,last⟩ := bind_ok pass
      obtain ⟨_,_,left,mid⟩ := (valid x).sound start first
      obtain ⟨_,_,right,final⟩ := ih.sound mid last
      exact ⟨_,_,left.then_ right,final⟩
    · intro _ _ _ _ _ start read
      rw [List.flatMap_cons] at read
      obtain ⟨_,_,left,right⟩ := read.split
      obtain ⟨_,pass,mid⟩ := (valid x).complete start left
      obtain ⟨out,rest,final⟩ := ih.complete mid right
      refine ⟨out,?_,final⟩
      rw [List.foldlM_cons,pass]
      exact rest

private theorem add_line (family : String) (columns : Bool) (line : Vive.Source.Line) :
    Appends (if columns then line.words.take 1 else line.words) (CodeGroup.Builder.row family columns · line) := by
  have all := Appends.fold (xs := line.words) (fun s => [s]) _ (add_member family line)
  cases columns
  · simpa [CodeGroup.Builder.row] using all
  cases h : line.words with
  | nil => simpa [CodeGroup.Builder.row,h,pure,Except.pure] using all
  | cons k rest => simpa [CodeGroup.Builder.row,h] using add_member family line k

def names (body : Array Vive.Source.Line) (columns := false) : List String :=
  (body.toList.drop columns.toNat).flatMap fun line => if columns then line.words.take 1 else line.words

def vocabulary (d : Vive.Source.Declaration) := names d.body (CodeColumns.schema? d).isSome

theorem body (family : String) (lines : Array Vive.Source.Line) (columns : Bool) :
    Appends (names lines columns) (lines.foldlM (CodeGroup.Builder.row family columns) · (start := columns.toNat)) := by
  simp only [names,Lists.foldlM_drop]
  exact Appends.fold _ _ (add_line family columns)

def Numbered (tokens : List String) (entries : List Entry) : Prop :=
  entries ≠ [] ∧ ∃ next, Reads [] 0 tokens entries next

structure Group (g : CodeGroup) (tokens : List String) : Prop where
  numbered : Numbered tokens g.members.toList
  index : Indexed g.byName g.members.toList

/-- The stored family is the linked header name. Column data is
    attached later, after the members and their ordinals are known. -/
theorem read_identity (ok : CodeGroup.read d columns = .ok g) :
    g.family = d.header.words[1]! ∧ g.attributes = none := by
  obtain ⟨_,_,done⟩ := bind_ok ok
  split at done <;> try contradiction
  cases done
  exact ⟨rfl,rfl⟩

theorem read_sound (ok : CodeGroup.read d columns = .ok g) : Group g (names d.body columns) := by
  obtain ⟨_,folded,last⟩ := bind_ok ok
  obtain ⟨_,_,parsed,model⟩ := (body ..).sound (Model.start d.body columns) folded
  rw [←model.list] at parsed
  have index := model.index
  rw [←model.list] at index
  split at last
  · contradiction
  · rename_i filled
    cases last
    exact ⟨⟨by simpa [Array.isEmpty] using filled,_,parsed⟩,index⟩

theorem read_iff : (∃ g, CodeGroup.read d columns = .ok g ∧ g.members.toList = entries) ↔
    Numbered (names d.body columns) entries := by
  constructor
  · rintro ⟨_,ok,rfl⟩
    exact (read_sound ok).numbered
  · rintro ⟨filled,_,read⟩
    obtain ⟨b,folded,model⟩ := (body (d.sourceName?.getD d.header.words[1]!) d.body columns).complete (Model.start d.body columns) read
    refine ⟨{family := d.header.words[1]!, site := d.header, byName := b.byName, members := b.members},?_,model.list⟩
    have nonempty : b.members.isEmpty = false := by
      rw [←model.list] at filled
      simpa [Array.isEmpty] using filled
    simp only [CodeGroup.read,folded,bind,Except.bind,nonempty,Bool.false_eq_true,↓reduceIte,pure,Except.pure]

end ViveProofs.Codes
