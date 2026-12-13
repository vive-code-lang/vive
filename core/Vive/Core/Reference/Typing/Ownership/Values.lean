-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Substitution
import Vive.Core.Typing.Duties
import Vive.Core.Requirements.StructuralProof
import Vive.Core.Reference.FrameOccupancy.Inventory
import Vive.Core.Reference.Typing.Frame

/-! A closed structural permission visits each represented field type.
    Induction on the held value covers recursive specializations of
    any finite depth. -/
namespace Vive.Core.Reference.Typed
open FrameOccupancy.Composition Ownership Analysis.Reachable

structure Inert (rs : List Record) (t : Ty) : Prop where
  value : ∀ {r : Resources} (a : Asset) v, @Shaped r rs (layout rs t) v → a.value v = 0

private def Outer (P : Ty → Prop) : Layout → Prop
  | .word | .octet | .fp _ | .reference _ | .span | .bytes | .text | .slice _ => True
  | .product ts => ∀ t ∈ ts, P t
  | .choice tags => ∀ ts ∈ tags, ∀ t ∈ ts, P t
  | _ => False

private theorem contained {r : Resources} {P : Ty → Prop} (a : Asset) (next : ∀ t, P t → Outer P (layout rs t))
    (held : Shaped rs k v) (outer : Outer P k) : a.value v = 0 := by
  induction held with
  | product size fields ih =>
    rw [Asset.record]
    apply weight.zero
    intro v mem
    obtain ⟨i,hit,rfl⟩ := List.getElem_of_mem mem
    rename_i ts vs
    have it := List.getElem_mem (l := ts.zip vs) (n := i) (by simp [size, hit])
    rw [List.getElem_zip] at it
    exact ih _ _ it (next _ (outer _ (List.getElem_mem (by omega))))
  | choice tag fields ih =>
    have tail := ih (outer _ (List.mem_of_getElem? tag))
    simpa only [Asset.record,weight.cons,Asset.word,Nat.zero_add] using tail
  | _ => first | contradiction | simp

private theorem integer (d : IntDomain) : Outer P (.integer d) := by
  unfold Layout.integer; split <;> trivial

private theorem closed {step : Ty → Option ParamStep} (read : Ty.collectParams step t = some [])
    (rule : ∀ (u : Ty) (P : Ty → Prop), (step u).isSome → (∀ n ∈ ParamStep.parameters step u, False) →
      (∀ xs, ParamStep.children step u = .ok xs → ∀ v ∈ xs, P v) → Outer P (layout rs u)) :
    Inert rs t := by
  let known := Reach [t] (ParamStep.children step)
  have okay (u) (path : known u) : Outer known (layout rs u) := by
    obtain ⟨admit,names⟩ := Ty.collectParams_covers read path
    exact rule u known admit (fun n hit => List.not_mem_nil (names n hit))
      (fun _ read _ member => .step path read member)
  exact ⟨fun {_} a _ value => contained a okay value (okay t (.root (by simp)))⟩

theorem inert_scalar (scalar : t.isScalar) : Inert rs t := by
  have ok : Outer (fun _ => False) (layout rs t) := by
    cases t <;> first | contradiction | trivial | exact integer _
  exact ⟨fun {_} a _ h => contained a (fun _ no => no.elim) h ok⟩

theorem inert_borrowed (borrow : t.isBorrowed) : Inert rs t := by
  have ok : Outer (fun _ => False) (layout rs t) := by
    cases t <;> first | contradiction | trivial | rename_i k; cases k <;> trivial
  exact ⟨fun {_} a _ h => contained a (fun _ no => no.elim) h ok⟩

private theorem part {r : Record} (h : v ∈ (r.caseFields args tag).map (·.1.ty)) :
    v ∈ (r.fieldsAt args).map Field.ty := by
  obtain ⟨⟨f,i⟩,source,rfl⟩ := List.mem_map.mp h
  have in_ := List.mem_map_of_mem (f := Prod.fst) source
  simp only [Record.caseFields,List.zipIdx_map_fst] at in_
  exact List.mem_map_of_mem (List.mem_of_mem_drop (List.mem_of_mem_take in_))

private theorem nominal {r : Record} (found : findDecl? rs Record.name n = some r)
    (native : r.isHostOwned = false) (covers : ∀ t ∈ (r.fieldsAt args).map Field.ty, P t) :
    Outer P (layout rs (.named n args)) := by
  rw [findDecl?_eq] at found
  simp only [layout,found,native,Bool.false_eq_true,↓reduceIte]
  split
  · exact covers
  · intro ts member t hit
    obtain ⟨i,at_⟩ := List.getElem?_of_mem member
    rw [Record.payloadTypes_at] at at_
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp at_
    exact covers t (part hit)

/-- With all parameter requirements discharged, a value permitting
    duplication or forgetting contains zero owner assets. -/
theorem inert_permission (h : Ty.useParams rs use t = some []) (unshared : (use == .share) = false) : Inert rs t := by
  simp only [Ty.useParams,ValueUse.step,unshared,Bool.false_eq_true,↓reduceIte] at h
  unfold ParamStep.value at h
  apply closed h
  intro ty P ok empty elems
  cases ty <;> try contradiction
  all_goals try trivial
  case integer d => exact integer d.storage
  case host k => cases k <;> trivial
  case var n => exact (empty n (by simp [ParamStep.parameters])).elim
  case array n elem =>
    intro u member
    obtain rfl := List.eq_of_mem_replicate member
    exact elems _ rfl _ (by simp)
  case named n args =>
    obtain ⟨step, hit⟩ := Option.isSome_iff_exists.mp ok
    cases eq : findDecl? rs Record.name n with
    | none => simp [eq] at hit
    | some r =>
      by_cases allowed : (r.derives.contains use && !r.isResource && !r.isHostOwned &&
        r.anchor.isNone && r.pairedFields.isNone) = true
      · have native : r.isHostOwned = false := by
          simp only [Bool.and_eq_true,Bool.not_eq_true'] at allowed
          exact allowed.1.1.2
        exact nominal eq native (elems _ (by simp only [ParamStep.children,eq,bind,Option.bind,guard,allowed,if_true]; rfl))
      · simp only [eq,bind,Option.bind,guard,allowed,if_false] at hit; contradiction

open Typing

private theorem fields {r : Record} (duty : k = Duty.copy ∨ k = .forget)
    (found : findDecl? rs Record.name name = some r)
    (read : k.children rs (.named name args) = some ts) :
    r.isHostOwned = false ∧ ts = (r.fieldsAt args).map Field.ty := by
  rcases duty with rfl | rfl <;> dsimp only [Duty.children] at read <;>
    simp only [found,bind,Option.bind,guard, show (Duty.copy == Duty.copy) = true from rfl,
      show (Duty.forget == Duty.copy) = false from rfl, Bool.false_eq_true, ↓reduceIte] at read
  all_goals
    repeat' first | contradiction | split at read
    rename_i valid
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at valid
    split at valid <;> try contradiction
    rename_i ok
    exact ⟨ok.1.2,(Option.some.inj read).symm⟩

/-- A closed declarative permission justifies every physical payload
    duplicated or forgotten by a concrete activation. -/
theorem inert_declared (nominals : ∀ r ∈ rs, Nominal rs r) (closed_ : Typing.Closed rs permits)
    (duty : k = Duty.copy ∨ k = .forget) (allow : (k,t) ∈ permits) (form : Representation rs [] t) :
    Inert rs t := by
  let permitted := fun u => (k,u) ∈ permits ∧ Representation rs [] u
  have next (ty) (p : permitted ty) : Outer permitted (layout rs ty) := by
    obtain ⟨cs,read,valid⟩ := closed_ _ (Std.HashSet.mem_toList.mpr p.1)
    change k.children rs ty = some cs at read
    rcases p.2 with borrowed | ⟨flag,typed⟩
    · cases ty <;> first | contradiction | trivial | rename_i c; cases c <;> trivial
    cases typed
    case var unknown => contradiction
    case named found count _ _ _ args =>
      obtain ⟨plain_,rfl⟩ := fields duty found read
      have original := nominals _ (List.mem_of_find?_eq_some ((findDecl?_eq ..).symm.trans found))
      exact nominal found plain_ (fun v h => ⟨valid v h, original.field count (by assumption) h⟩)
    case array elem =>
      intro u member
      obtain rfl := List.eq_of_mem_replicate member
      rcases duty with rfl | rfl <;> cases read <;> exact ⟨valid _ (by simp),.inr ⟨false,elem⟩⟩
    case integer d => exact integer _
    all_goals first | trivial | rcases duty with rfl | rfl <;> contradiction
  exact ⟨fun {_} a _ shape => contained a next shape (next t ⟨allow,form⟩)⟩

end Vive.Core.Reference.Typed
