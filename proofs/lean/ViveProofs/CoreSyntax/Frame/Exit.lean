-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.ExitGroup

/-! An individual exit token selects a visible formal. A group token carries the full brand, so the exit can
    describe private storage without exposing its member names. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame Use exitPart exitTokens hidden)
open Vive.FrameCalls (Proc Slot)
open Layouts (Segments)

def VisibleSlot (frames : List Frame) (caller : Proc) (name : String) :=
  ∃ s ∈ caller.slots, s.name = name ∧ ∀ n, ¬Encapsulated frames caller s n

def Admissible (frames : List Frame) (caller : Proc) (w : String) :=
  ∀ s ∈ caller.slots, s.name = fieldName w → VisibleSlot frames caller (fieldName w)

theorem ordinary_exit (schemas : Collection ms fs) (off : ¬marked '%' w) :
    exitPart fs caller w render = .ok ts ↔ Admissible fs caller w ∧ ts = [w] := by
  have plain : ¬ w.startsWith "%" := fun h => off (marked_iff.mp h)
  have name_ : (w.splitOn ":").head! = fieldName w := Text.splitOn_head w ':'
  have free (s) : (hidden fs caller s).isNone ↔ ∀ n, ¬Encapsulated fs caller s n := by
    simp only [←hidden_iff schemas]
    cases hidden fs caller s <;> simp
  have seen : (caller.slots.any fun x => x.name == fieldName w && (hidden fs caller x).isNone) ↔
      VisibleSlot fs caller (fieldName w) := by
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,free,VisibleSlot]
  simp only [exitPart,Text.isPrefixOf_eq,plain,if_false,name_]
  cases eq : caller.slots.find? (·.name == fieldName w) with
  | none =>
    have ok : Admissible fs caller w := fun s m n => (List.find?_eq_none.mp eq s m (beq_iff_eq.mpr n)).elim
    simp [pure,Except.pure,bind,Except.bind,ok,eq_comm]
  | some s =>
    have mem := List.mem_of_find?_eq_some eq
    have cmp := List.find?_some eq
    have same : s.name = fieldName w := beq_iff_eq.mp cmp
    have req : Admissible fs caller w ↔ VisibleSlot fs caller (fieldName w) :=
      ⟨fun h => h s mem same, fun h _ _ _ => h⟩
    simp only [req]
    cases access : hidden fs caller s with
    | none =>
      have ok : VisibleSlot fs caller (fieldName w) := ⟨s,mem,same,(free s).mp (by simp [access])⟩
      simp [access,ok,pure,Except.pure,bind,Except.bind,eq_comm]
    | some brand =>
      rw [←seen]
      simp only [access]
      cases caller.slots.any (fun x => x.name == fieldName w && (hidden fs caller x).isNone) <;>
        simp [pure,Except.pure,bind,Except.bind,eq_comm]

def ResultPart (frames : List Frame) (caller : Proc) (render : Use → List String) (w : String) (ts : List String) :=
  (∃ u, Chosen frames w u ∧ Contains caller u.frame ∧ ts = render u) ∨
  (¬marked '%' w ∧ Admissible frames caller w ∧ ts = [w])

theorem exit_part (schemas : Collection ms fs) : exitPart fs caller w render = .ok ts ↔ ResultPart fs caller render w ts := by
  by_cases h : marked '%' w
  · simp only [group_render schemas h,ResultPart,h,not_true_eq_false,false_and,or_false]
  · have no (u) : ¬Chosen fs w u := fun sel => h sel.marker
    simp [ordinary_exit schemas h,ResultPart,no,h]

theorem exit_iff (schemas : Collection ms fs) :
    exitTokens fs caller ws render = .ok ts ↔ Segments (ResultPart fs caller render) ws ts :=
  Segments.flatMapM_iff (fun _ _ => exit_part schemas)

theorem exit_contains (schemas : Collection ms fs) (words : exitTokens fs caller ws render = .ok ts)
    (member : w ∈ ws) (sel : Chosen fs w u) : Contains caller u.frame := by
  obtain ⟨_,parts,_⟩ := (exit_iff schemas).mp words
  obtain ⟨_,_,part⟩ := parts.target member
  rcases part with ⟨other,alt,has,_⟩ | ⟨off,_⟩
  · have same := (resolve_iff schemas (marked_iff.mpr sel.marker)).mpr sel
    have eq := Except.ok.inj (same.symm.trans ((resolve_iff schemas (marked_iff.mpr sel.marker)).mpr alt))
    simpa [eq] using has
  · exact False.elim (off sel.marker)

theorem exit_public (schemas : Collection ms fs) (words : exitTokens fs caller ws render = .ok ts)
    (member : w ∈ ws) (off : ¬marked '%' w) (has : slot ∈ caller.slots) (same : slot.name = fieldName w) :
    VisibleSlot fs caller (fieldName w) := by
  obtain ⟨_,parts,_⟩ := (exit_iff schemas).mp words
  obtain ⟨_,_,part⟩ := parts.target member
  rcases part with ⟨u,sel,_⟩ | ⟨_,safe,_⟩
  · exact False.elim (off sel.marker)
  · exact safe slot has same

end ViveProofs.CoreSyntax.Schemas

