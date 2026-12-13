-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Visible
import ViveProofs.Text.Cursor

/-! Every selected frame retains all of its declared field positions
    and brands. Each printed place reparses as the same field, with
    its selected storage kind and corresponding live bit. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame Use spell)
open Vive.SourceSlots (Field parse)
open Header (Name)

def storage (u : Use) (x : Field) : Field :=
  {x with kind := if x.name ∈ u.live then x.kind else .vacant}

def Active (u : Use) (x : Field) := x.name ∈ u.live ∧ x.kind ≠ .vacant

private theorem colon (ok : Name (x : Field).name) : x.token.contains ':' ↔ x.kind ≠ .vacant := by
  have no := ok.excludes (c := ':') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
  change ':' ∉ x.name.data at no
  rw [Text.contains_iff]
  cases k : x.kind <;> simp [k,Field.token,no] <;> exact List.mem_cons_self

theorem spelling (u : Use) (f : Field) : spell u f = (storage u f).token := by
  by_cases h : f.name ∈ u.live <;> simp [spell,storage,h,Field.token]

theorem parses {x : Field} (ok : Name x.name) : parse (spell u x) = .ok (storage u x) := by
  rw [spelling]
  exact token ok

theorem live_iff {x : Field} (ok : Name x.name) : (spell u x).contains ':' ↔ Active u x := by
  rw [spelling,colon (x := storage u x) ok]
  by_cases present : x.name ∈ u.live <;> simp [storage,present,Active]

theorem width (u : Use) :
    u.frame.slots.length = u.frame.fields.length ∧ u.tokens.length = u.frame.fields.length := by
  simp [Use.tokens,Frame.slots]

theorem position {i : Nat} (h : (u : Use).frame.fields[i]? = some x) :
    u.frame.slots[i]? = some (slotAt u.frame i x) ∧ u.tokens[i]? = some (spell u x) := by
  simp [Use.tokens,Frame.slots,slotAt,List.getElem?_zipIdx,h]

def Placed (u : Use) (i : Nat) (slot : Vive.FrameCalls.Slot) (t : String) :=
  ∃ x, u.frame.fields[i]? = some x ∧ slot = slotAt u.frame i x ∧
    parse t = .ok (storage u x) ∧ (t.contains ':' ↔ Active u x)

theorem placed {i : Nat} (source : Proper (u : Use).frame) (slot : u.frame.slots[i]? = some s) :
    ∃ t, u.tokens[i]? = some t ∧ Placed u i s t := by
  cases field_ : u.frame.fields[i]? with
  | none => simp [Use.tokens,Frame.slots,List.getElem?_zipIdx,field_] at slot
  | some x =>
    obtain ⟨brand,t⟩ := position field_
    have ok := source.fields _ (List.mem_of_getElem? field_)
    exact ⟨_,t,x,field_,Option.some.inj (slot.symm.trans brand),parses ok,live_iff ok⟩

theorem identity (f : Frame) (a b : List String) : (Use.mk f a).frame.slots = (Use.mk f b).frame.slots := rfl

end ViveProofs.CoreSyntax.Schemas

