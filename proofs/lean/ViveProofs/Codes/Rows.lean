-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Members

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

private theorem add_line (family : String) (line : Vive.Source.Line) :
    Appends line.words (CodeGroup.Builder.row family · line) := by
  have each := Appends.fold (xs := line.words) (fun s => [s]) _ (add_member family line)
  simpa [CodeGroup.Builder.row] using each

def names (body : Array Vive.Source.Line) : List String := body.toList.flatMap (·.words)

theorem body (family : String) (lines : Array Vive.Source.Line) :
    Appends (names lines) (lines.foldlM (CodeGroup.Builder.row family) ·) := by
  simp only [names, ← Array.foldlM_toList]
  exact Appends.fold _ _ (add_line family)

def Numbered (tokens : List String) (entries : List Entry) : Prop :=
  entries ≠ [] ∧ ∃ next, Reads [] 0 tokens entries next

structure Group (g : CodeGroup) (tokens : List String) : Prop where
  numbered : Numbered tokens g.members.toList
  index : Indexed g.byName g.members.toList

/-- The stored family is the linked header name. Column data is
    attached later, after the members and their ordinals are known. -/
theorem read_identity (ok : CodeGroup.read d = .ok g) :
    g.family = d.header.words[1]! ∧ g.attributes = none := by
  obtain ⟨_,_,done⟩ := bind_ok ok
  split at done <;> try contradiction
  cases done
  exact ⟨rfl,rfl⟩

theorem read_sound (ok : CodeGroup.read d = .ok g) : Group g (names d.body) := by
  obtain ⟨_,folded,last⟩ := bind_ok ok
  obtain ⟨_,_,parsed,model⟩ := (body ..).sound (Model.start d.body) folded
  rw [←model.list] at parsed
  have index := model.index
  rw [←model.list] at index
  split at last
  · contradiction
  · rename_i filled
    cases last
    exact ⟨⟨by simpa [Array.isEmpty] using filled,_,parsed⟩,index⟩

theorem read_iff : (∃ g, CodeGroup.read d = .ok g ∧ g.members.toList = entries) ↔
    Numbered (names d.body) entries := by
  constructor
  · rintro ⟨_,ok,rfl⟩
    exact (read_sound ok).numbered
  · rintro ⟨filled,_,read⟩
    obtain ⟨b,folded,model⟩ := (body (d.sourceName?.getD d.header.words[1]!) d.body).complete (Model.start d.body) read
    refine ⟨{family := d.header.words[1]!, byName := b.byName, members := b.members},?_,model.list⟩
    have nonempty : b.members.isEmpty = false := by
      rw [←model.list] at filled
      simpa [Array.isEmpty] using filled
    simp only [CodeGroup.read,folded,bind,Except.bind,nonempty,Bool.false_eq_true,↓reduceIte,pure,Except.pure]

end ViveProofs.Codes
