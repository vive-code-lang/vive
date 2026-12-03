-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Frames.Closing
import ViveProofs.Parser.Declarations.Document

/-! Every new procedure or nominal place entry claims its declared
    name in the same namespace as value declarations. -/
namespace ViveProofs.Parser.Modules
open Vive.Surface (Cursor Token)
open Vive.Surface.Frame (Entry Pending readDeclaration)
open Vive.Surface.Parser (placeName? claimPlace duplicate readPlace)
open Frames.Entries (Batch entries_iff)
open Declarations (Claims Terminated)
open Std (HashSet)

structure Context (s : Cursor) : Prop where
  ordinary : Ordinary s
  marked : Terminated s.tokens

theorem Context.next (h : Context s) (step : Span s t) : Context t :=
  ⟨h.ordinary.next step,step.tokens.symm ▸ h.marked⟩

def placeNames (entries : List Entry) :=
  entries.filterMap fun x => placeName? x.declaration

theorem claimed_iff {entries : List Entry} : Reads (entries.foldlM (claimPlace site) seen) s used t ↔
    Claims seen (placeNames entries) used ∧ s = t := by
  induction entries generalizing seen s with
  | nil =>
    simp
    intro _
    exact ⟨fun eq => by cases eq; exact .nil,fun h => by cases h; rfl⟩
  | cons x xs ih =>
    rw [List.foldlM_cons,reads_bind]
    cases eq : placeName? x.declaration with
    | none => simp [claimPlace,eq,ih,placeNames,and_assoc]
    | some n =>
      simp [claimPlace,eq,ih,placeNames,reads_ite,duplicate,and_assoc,exists_and_left]
      constructor
      · rintro ⟨fresh,rest,eq⟩; exact ⟨.cons fresh rest,eq⟩
      · rintro ⟨h,eq⟩; cases h with | cons fresh rest => exact ⟨fresh,rest,eq⟩

theorem declaration_iff (ok : Terminated s.tokens) : Reads (readDeclaration pending regular) s out t ↔
    ∃ xs, Batch pending.unit.file regular s xs t ∧ pending.addEntries xs = out := by
  simp [readDeclaration,entries_iff ok]

theorem place_iff (ok : Terminated s.tokens) : Reads (readPlace pending seen) s (out,used) t ↔
    ∃ xs, Batch pending.unit.file true s xs t ∧ pending.addEntries xs = out ∧ Claims seen (placeNames xs) used := by
  simp [readPlace,entries_iff ok,claimed_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,_,entry,_,claim,rfl,e,rfl⟩; exact ⟨_,entry,e,claim⟩
  · rintro ⟨_,entry,e,claim⟩; exact ⟨_,_,entry,_,claim,rfl,e,rfl⟩

/-- The associated frame entries of a read, alongside the optional
    value entry. Mixed named imports contribute to both modules. -/
structure Event (α : Type) where
  value : Option α
  entries : List Entry

def values (events : List (Event α)) := events.filterMap Event.value
def places (events : List (Event α)) := events.flatMap Event.entries

def publish (p : Pending) (event : Event α) (q : Pending) := p.addEntries event.entries = q

theorem publish_iff {events : List (Event α)} :
    Declarations.Updates publish p events q ↔ p.addEntries (places events) = q := by
  induction events generalizing p with
  | nil => exact ⟨fun h => by cases h; rfl,fun h => by cases h; exact .nil⟩
  | cons x xs ih =>
    change _ ↔ p.addEntries (x.entries ++ places xs) = q
    rw [Frames.Entries.add_append,←ih]
    constructor
    · intro h
      cases h with | cons edge tail => cases edge; exact tail
    · exact fun tail => .cons rfl tail

end ViveProofs.Parser.Modules
