-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Literal
import ViveProofs.CoreSyntax.Frame.Groups.Plan

/-! The slots used to decide visibility and the final expanded
    formals align at every position. A generated formal has an
    original schema, member name and nominal position. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.FrameSyntax (Frame Use)
open Vive.FrameCalls (Slot)
open Vive.Source (Field Formal)
open Vive.Frontend.Layouts (MemberNames)
open Layouts (Matches)

inductive Trace (fs : List Frame) (ns : MemberNames) : Slot → Formal → Prop where
  | plain {f : Formal} (valid : Header.Name f.name) (own : f.brand = none) : Trace fs ns ⟨f.name,none⟩ f
  | member (use_ : Chosen fs w u) (pos : u.frame.fields[i]? = some x) :
    Trace fs ns (slotAt u.frame i x) (formal ns u x i)

theorem Trace.key (schemas : Collection ms fs) (t : Trace fs ns s f) : Header.Name s.name := by
  cases t with
  | plain n _ => exact n
  | member c loc => exact (c.original schemas).1.ready.toProper.fields _ (List.mem_of_getElem? loc)

private def formals (vs : List Field) := vs.filterMap fun
  | .slot f => some f
  | _ => none

private theorem members (sel : Chosen fs w u) : Matches (Trace fs ns) (brands u.frame) (formals (fields ns u)) := by
  have aux (xs : List (Vive.SourceSlots.Field × Nat)) (input : xs ⊆ u.frame.fields.zipIdx) :
      Matches (Trace fs ns) (xs.map fun (x,i) => slotAt u.frame i x)
        (formals (xs.map fun (x,i) => .slot (formal ns u x i))) := by
    induction xs with
    | nil => exact .nil
    | cons p xs ih =>
      obtain ⟨x,i⟩ := p
      have hit := List.mem_zipIdx_iff_getElem?.mp (input List.mem_cons_self)
      exact .cons (.member sel hit) (ih fun _ m => input (List.mem_cons_of_mem _ m))
  exact aux _ fun _ h => h

theorem unique_use (ok : Collection ms fs) (left : Chosen fs w u) (right : Chosen fs w v) : u = v := by
  have mark : w.startsWith "%" := marked_iff.mpr left.marker
  exact Except.ok.inj (((resolve_iff ok mark).mpr left).symm.trans ((resolve_iff ok mark).mpr right))

private theorem part (schemas : Collection ms fs) (good : WellFormed f) (authored : Part fs f.entryToken result_)
    (fields_ : Item fs ns f ys) : Matches (Trace fs ns) result_.slots (formals ys) := by
  cases f with
  | slot x =>
    obtain ⟨no,shape⟩ := individual x good.1
    rcases authored with ⟨u,c,_⟩ | ⟨_,rfl⟩
    · exact False.elim (no c.marker)
    rw [shape,show ys = [Field.slot x] from fields_]
    exact .cons (.plain good.1 good.2) .nil
  | capability tok =>
    obtain ⟨no,shape⟩ := capability good
    rcases authored with ⟨u,c,_⟩ | ⟨_,rfl⟩
    · exact False.elim (no c.marker)
    simp only [Field.entryToken,shape,show ys = [Field.capability tok] from fields_]
    exact .nil
  | group tok =>
    rcases authored with ⟨u,c,rfl⟩ | ⟨no,_⟩
    · rcases fields_ with ⟨v,sel,rfl⟩ | ⟨off,_⟩
      · cases unique_use schemas c sel
        exact members c
      · exact False.elim (off good)
    · exact False.elim (no good)

private theorem app (a : Matches rule xs ys) (b : Matches rule vs ws) : Matches rule (xs++vs) (ys++ws) := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h ih

private theorem combined {xs : List Field} (schemas : Collection ms fs) (ok : ∀ f ∈ xs, WellFormed f)
    (source : Matches (Part fs) (xs.map Field.entryToken) parts) (parts_ : Matches (Item fs ns) xs groups_) :
    Matches (Trace fs ns) (parts.flatMap Vive.FrameSyntax.Entry.slots) (formals groups_.flatten) := by
  induction parts_ generalizing parts with
  | nil => cases source; exact .nil
  | cons first _ ih =>
    cases source with
    | cons piece more =>
      obtain ⟨valid,tail⟩ := List.forall_mem_cons.mp ok
      simpa only [List.flatMap_cons,List.flatten_cons,formals,List.filterMap_append] using
        app (part schemas valid piece first) (ih tail more)

theorem mirrored {xs : List Field} (schemas : Collection ms fs) (valid : ∀ f ∈ xs, WellFormed f)
    (source : Input fs (xs.map Field.entryToken) shape) (done : Entry fs ns xs (q : Vive.Source.Signature).entry) :
    Matches (Trace fs ns) shape.slots q.formals := by
  obtain ⟨ss,lex,rfl⟩ := source
  obtain ⟨ys,parts,eq⟩ := done
  change Matches (Trace fs ns) _ (formals q.entry)
  rw [←eq]
  exact combined schemas valid lex parts

end ViveProofs.CoreSyntax.Schemas.Groups
