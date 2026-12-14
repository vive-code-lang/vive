-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Reference

/-! Resolution of full, empty and declared frame states. Name
    uniqueness makes lookup depend only on membership. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame Use resolve reference)
open Header (Name bind_iff)

theorem find {xs : List α} (key : α → String) (unique : (xs.map key).Nodup) :
    xs.find? (key · == n) = some x ↔ x ∈ xs ∧ key x = n := by
  constructor
  · intro h
    exact ⟨List.mem_of_find?_eq_some h,beq_iff_eq.mp (List.find?_some (p := fun a => key a == n) h)⟩
  · rintro ⟨mem,eq⟩
    cases h : xs.find? (key · == n) with
    | none => exact False.elim (List.find?_eq_none.mp h x mem (beq_iff_eq.mpr eq))
    | some y =>
      exact congrArg some (projected unique (List.mem_of_find?_eq_some h) mem ((beq_iff_eq.mp (List.find?_some (p := fun a => key a == n) h)).trans eq.symm))

theorem find_frame (ok : Collection ms fs) : fs.find? (·.key == n) = some f ↔ f ∈ fs ∧ f.key = n :=
  find Frame.key ok.2

theorem find_state (f : Frame) (ready : Proper f) : f.states.lookup n = some ns ↔ (n,ns) ∈ f.states := by
  have issued {ls} (h : f.states.lookup n = some ls) : (n,ls) ∈ f.states := by
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp h
    rw [eq]
    simp
  constructor
  · exact issued
  · intro mem
    have full : (f.states.lookup n).isSome := List.lookup_isSome_iff.mpr ⟨_,mem,by simp⟩
    obtain ⟨xs,found⟩ := Option.isSome_iff_exists.mp full
    have e := projected ready.unique (issued found) mem rfl
    rwa [(Prod.mk.inj e).2] at found

inductive Selection (f : Frame) : Option String → Option (List String) → Prop where
  | full : Selection f none none
  | empty : Selection f (some "empty") (some [])
  | named (mem : (n,ns) ∈ f.states) : Selection f (some n) (some ns)

theorem select_iff (ready : Proper f) : f.select state = .ok live ↔ Selection f state live := by
  constructor
  · intro ok
    unfold Frame.select at ok
    split at ok
    · cases ok; exact .full
    · cases ok; exact .empty
    · split at ok
      · rename_i ns eq
        rw [f.lookup_state] at eq
        cases ok
        exact .named ((find_state f ready).mp eq)
      · cases ok
  · intro h; cases h with
    | full | empty => rfl
    | named mem =>
      have ne := (ready.states _ _ mem).2.1
      simp [Frame.select,ne,f.lookup_state,(find_state f ready).mpr mem]

theorem Selection.key (sel : Selection f state live) (ok : Proper f) : ∀ s, state = some s → Name s := by
  rintro s eq
  cases sel with
  | full => cases eq
  | empty =>
    cases eq
    change Grammar.Lexical.Initial 'e' ∧ ∀ c ∈ ['m','p','t','y'], Grammar.Lexical.Subsequent c true
    simp [Grammar.Lexical.Subsequent,Grammar.Lexical.Initial]
  | named mem => cases eq; exact (ok.states _ _ mem).1

theorem Selection.members (sel : Selection f state live) (ok : Proper f) : Members f (live.getD (names f)) := by
  cases sel with
  | full => exact ⟨ok.distinct,by simp⟩
  | empty => simp [Members]
  | named mem => exact (ok.states _ _ mem).2.2

def Chosen (frames : List Frame) (w : String) (u : Use) :=
  ∃ state, (Ref w u.frame.key state ∧ Clear u.frame.key) ∧ u.frame ∈ frames ∧ Selection u.frame state u.selected

theorem Chosen.clear (h : Chosen fs w u) : Clear u.frame.key := by
  obtain ⟨_,form,_⟩ := h
  exact form.2

theorem resolve_iff {w : String} (schemas : Collection ms fs) (mark : w.startsWith "%") :
    resolve fs w = .ok u ↔ Chosen fs w u := by
  constructor
  · intro ok
    unfold resolve at ok
    obtain ⟨⟨n,state⟩,word,rest⟩ := bind_iff.mp ok
    dsimp only at rest
    split at rest
    · rename_i f at_
      obtain ⟨live,selected,finish⟩ := bind_iff.mp rest
      cases finish
      obtain ⟨mem,rfl⟩ := (find_frame schemas).mp at_
      obtain ⟨form,key,_⟩ := (reference_iff mark).mp word
      exact ⟨state,⟨form,key⟩,mem,(select_iff (schemas.ready mem).toProper).mp selected⟩
    · cases rest
  · obtain ⟨f,live⟩ := u
    rintro ⟨state,⟨form,key⟩,mem,sel⟩
    have ready := (schemas.ready mem).toProper
    have word := (reference_iff mark).mpr ⟨form,key,fun s e => clear_name (sel.key ready s e)⟩
    have used := (find_frame schemas).mpr ⟨mem,rfl⟩
    have selected := (select_iff ready).mpr sel
    simp [resolve,word,used,selected,bind,Except.bind,pure,Except.pure]

def selectedNames (u : Use) := u.selected.getD (names u.frame)

theorem active_iff (mem : x ∈ (u : Use).frame.fields) :
    u.active x ↔ x.name ∈ selectedNames u ∧ x.type ≠ none := by
  have has : x.name ∈ names u.frame := List.mem_map.mpr ⟨_,mem,rfl⟩
  cases e : u.selected <;> simp [Use.active,selectedNames,e,has,Option.isSome_iff_ne_none]

theorem Chosen.original (c : Chosen fs w u) (schemas : Collection ms fs) :
    Origin ms u.frame ∧ Members u.frame (selectedNames u) := by
  obtain ⟨_,_,mem,sel⟩ := c
  exact ⟨schemas.origin mem,sel.members (schemas.ready mem).toProper⟩

end ViveProofs.CoreSyntax.Schemas

