-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Ownership.Frame

/-! A borrowed field can only be stored in an anchored constructor. Its
    declared roots remain outside the captured fields. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing

variable {g : Env} {t : Ty}

theorem no_loan (h : Formed lookup ps b t) : t.isLoan = false := by cases h <;> rfl

theorem fields_own (p : g.fields t = some ts) : t.isLoan = false := by
  cases t <;> first | contradiction | rfl

theorem payload_owns (p : g.payload t tag opening false = some ts) : t.isLoan = false := by
  cases t <;> first | contradiction | rfl

theorem declared (sig : Signature g) (bound : i < g.slots.size) :
    SlotType g.records g.caller.params (g.ty i) ∧ RootsMatch g (g.slot i) := by
  obtain ⟨shape,roots,_⟩ := sig.2.2.2.2.2.2.2 _ (slot_member g bound)
  exact ⟨shape,roots⟩

private theorem anchors {rs : List Record} (lookup : findDecl? rs Record.name n = some r)
    (anchor : r.anchor.isSome) : ((Ty.named n args).scopedRoots? rs).isSome := by
  have hit : rs.find? (·.name == n) = some r := by simpa [findDecl?] using lookup
  unfold Ty.scopedRoots?
  dsimp only
  change ((findDecl? rs Record.name n).bind _).isSome
  rw [lookup]
  dsimp only [Option.bind]
  split
  · rfl
  obtain ⟨t,eq⟩ := Option.isSome_iff_exists.mp anchor
  change ((r.anchor.bind _).bind _).isSome
  rw [eq]; rfl

private theorem has_roots (roots : RootsMatch g (g.slot d)) (anchoring : ((g.ty d).scopedRoots? g.records).isSome) :
    (g.roots d).isSome := by
  obtain ⟨r,hit⟩ := Option.isSome_iff_exists.mp anchoring
  simp only [Env.ty] at hit
  simp only [RootsMatch,hit] at roots
  cases r <;> obtain ⟨ns,found,_⟩ := roots
  all_goals
    obtain ⟨o,eq,_⟩ := Option.bind_eq_some.mp found
    simp [Env.roots,origins,eq]

private theorem anchored (nominal : ∀ r ∈ rs, Nominal rs r)
    (formation : Formed (findDecl? rs Record.name) ps b (.named n args))
    (lookup : findDecl? rs Record.name n = some r)
    (member : t ∈ (r.fieldsAt args).map Field.ty) (loan : t.isLoan) :
    ((Ty.named n args).scopedRoots? rs).isSome ∧ b = true := by
  cases formation with
  | named known count host _ anchoring actual =>
    cases Option.some.inj (known.symm.trans lookup)
    have nom := nominal _ (List.mem_of_find?_eq_some (by simpa [findDecl?] using lookup))
    have required : r.anchor.isSome := by
      cases empty : r.anchor.isSome <;> try rfl
      obtain ⟨s,hit,rfl⟩ := List.mem_map.mp member
      obtain ⟨f,mem,rfl⟩ := List.mem_map.mp hit
      have ok := nom.2.2.2 f mem
      simp only [FieldType,host,empty,Bool.false_eq_true,Bool.false_and,↓reduceIte] at ok
      have before := ok.1.substitute (.zip count actual)
      rcases before with h | h <;> exact Bool.noConfusion ((no_loan h).symm.trans loan)
    exact ⟨anchors lookup required, anchoring (by simp [Record.isScoped,required])⟩

private theorem packed (nominal : ∀ r ∈ g.records, Nominal g.records r)
    (formation : Formed (findDecl? g.records Record.name) ps b ty)
    (read : g.fields ty = some ts) (member : t ∈ ts) (loan : t.isLoan) :
    (ty.scopedRoots? g.records).isSome ∧ b = true := by
  cases ty <;> try contradiction
  case array =>
    cases read
    obtain rfl := (List.mem_replicate.mp member).2
    cases formation with | array child => exact Bool.noConfusion ((no_loan child).symm.trans loan)
  case named =>
    obtain ⟨r,lookup,layout⟩ := Option.bind_eq_some.mp read
    obtain ⟨_,_,fields⟩ := Option.bind_eq_some.mp layout
    cases fields
    exact anchored nominal formation lookup member loan

private theorem variant (nominal : ∀ r ∈ g.records, Nominal g.records r)
    (ty_ : SlotType g.records ps ty) (read : g.payload ty tag false false = some ts)
    (member : t ∈ ts) (loan : t.isLoan) : (ty.scopedRoots? g.records).isSome := by
  cases ty <;> try contradiction
  case named =>
    obtain ⟨r,lookup,layout⟩ := Option.bind_eq_some.mp read
    obtain ⟨_,_,fields⟩ := Option.bind_eq_some.mp layout
    cases fields
    apply (anchored nominal ty_ lookup ?_ loan).1
    obtain ⟨⟨f,i⟩,hit,rfl⟩ := List.mem_map.mp member
    have mem := List.mem_map_of_mem (f := Prod.fst) hit
    simp only [Record.caseFields,List.zipIdx_map_fst] at mem
    exact List.mem_map_of_mem (List.mem_of_mem_drop (List.mem_of_mem_take mem))

private theorem packed_roots (sig : Signature g) (nominal : ∀ r ∈ g.records, Nominal g.records r)
    (bound : d < g.slots.size)
    (fields : g.fields (g.ty d) = some ts ∨ ∃ tag, g.payload (g.ty d) tag false false = some ts)
    (member : t ∈ ts) (loan : t.isLoan) : (g.roots d).isSome := by
  obtain ⟨type_,roots⟩ := declared sig bound
  apply has_roots roots
  rcases fields with read | ⟨_,read⟩
  · have form : Formed g.record g.caller.params true (g.ty d) := by
      generalize g.ty d = ty at read type_ ⊢
      cases ty <;> first | contradiction | exact type_
    exact (packed nominal form read member loan).1
  · exact variant nominal type_ read member loan

/-- Capturing a live original loan would require its slot to be both
    a constructor field and one of the surviving parent slots. -/
theorem unconsumed (sig : Signature g) (nominal : ∀ r ∈ g.records, Nominal g.records r)
    (bound : d < g.slots.size)
    (fields : g.fields (g.ty d) = some (ids.map g.ty) ∨ ∃ tag, g.payload (g.ty d) tag false false = some (ids.map g.ty))
    (prod : Product g f d ids true) (loan : (g.ty i).isLoan) (original : f[i]? = some .live) : i ∉ ids := by
  intro hit
  obtain ⟨j,pos⟩ := List.mem_iff_getElem?.mp hit
  obtain ⟨src,roots⟩ := Option.isSome_iff_exists.mp (packed_roots sig nominal bound fields (List.mem_map_of_mem hit) loan)
  obtain ⟨survives,_,typed⟩ := prod src (by simp [roots])
  have covered := typed (i,j) (List.mem_zipIdx_iff_getElem?.mpr pos)
  simp only [loan,↓reduceIte] at covered
  cases covered True.intro with
  | named mem => exact (survives _ mem).2 hit
  | projection | choices => simp [original] at *

theorem exchange_field (sig : Signature g) (nominal : ∀ r ∈ g.records, Nominal g.records r)
    (bound : d < g.slots.size) (shape : Shape g (.exchangeField d ix field item)) : (g.ty item).isLoan = false := by
  obtain ⟨_,what,selected⟩ := shape
  have form := (declared sig bound).1
  split at what <;> try contradiction
  rename_i name args eq
  rw [eq] at form selected
  cases form with
  | slots ty =>
    change (g.fields (.named name args)).bind (·[field]?) = some (g.ty item) at selected
    obtain ⟨_,fields,hit⟩ := Option.bind_eq_some.mp selected
    cases active : (g.ty item).isLoan
    · rfl
    have bad := (packed nominal ty fields (List.mem_of_getElem? hit) active).2
    contradiction

end Vive.Core.Reference.Typed.Loans
