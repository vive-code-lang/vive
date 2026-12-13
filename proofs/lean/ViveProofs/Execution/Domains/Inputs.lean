-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Product
import ViveProofs.HostEntry.Arguments
import Vive.Core.Typing.Positions.Calls

/-! Valid host bindings supply canonical integer and Boolean values to their declared formals. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

open ViveProofs.HostEntry

theorem input (h : Binding rs ty x start v added) : Denotes ty v := by
  cases h <;> try trivial
  case integer d n valid =>
    intro _
    exact ⟨d.storage.rep.decode n,by simpa [IntDomain.contains] using valid.2,by rw [valid.1]⟩
  case boolean b => cases b <;> first | exact .inl rfl | exact .inr rfl
  case slice => cases ty <;> first | contradiction | trivial

open FrameOccupancy.Composition (layout)

private theorem elementType {elem : Vive.HostView.Element}
    (t : SlotType rs ps (.host (.slice elem))) : SlotType rs ps (.host elem.type) := by
  cases elem <;> exact t

private theorem suppliedValue (h : Binding rs ty x start v added) (forms : HostProducts rs)
    (decl : ∀ r ∈ rs, Nominal rs r) (type_ : SlotType rs ps ty) : Valid rs ty v := by
  have atom := input h
  revert atom ps
  induction h using Binding.rec (motive_2 := fun pairs _ values _ _ =>
    ∀ ps, (∀ p ∈ pairs, SlotType rs ps p.1) → Contents rs (.product (pairs.map Prod.fst)) (.record values)) <;>
    try intro ps valid atom
  case nil => exact .product rfl (by simp)
  case cons head tail ih it ps valid =>
    exact .cons (ih (valid _ (.head _)) (input head)) (it ps (fun p h => valid p (.tail _ h)))
  case record n r inputs start values added declared arity _ ih =>
    obtain ⟨r',found,view⟩ := valid
    rw [findDecl?,List.findM?_id,declared] at found
    cases Option.some.inj found
    obtain ⟨owned,empty⟩ := forms _ (List.mem_of_find?_eq_some declared) view
    have fields := (decl r (List.mem_of_find?_eq_some declared)).2.2.2
    have items := ih r.params (fun pair h => by
      obtain ⟨f,hit,eq⟩ := List.mem_map.mp (List.of_mem_zip h).1
      have ok := fields f hit
      simp only [FieldType,view,if_true] at ok
      rw [←eq]
      exact ok.2)
    rw [List.map_fst_zip (by simp [arity])] at items
    refine .mk atom (.reference (.mk True.intro ?_))
    simpa [layout,declared,owned,empty,Record.fieldsAt,Ty.subst_empty,Function.comp_def] using items
  case slice elem _ vs _ ty xs shape _ ih =>
    have kind : SlotType rs ps elem := by
      unfold Ty.hostElement? at shape
      split at shape <;> cases shape
      · exact elementType valid
      · trivial
    have eq : layout rs ty = .slice elem := by unfold Ty.hostElement? at shape; split at shape <;> cases shape <;> rfl
    have items := ih ps (fun p h => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact kind)
    refine .from eq rfl (.slice ?_ (by simp))
    intro v hit
    obtain ⟨i,idx⟩ := List.mem_iff_getElem?.mp (show v ∈ vs by simpa using hit)
    have bound : i < xs.length := by
      cases items with
      | plain => contradiction
      | product size _ => simpa only [←size,List.length_map] using (List.getElem?_eq_some_iff.mp idx).1
    exact items.field (by simp [bound]) idx
  case integer => exact Valid.integer atom
  case boolean => exact Valid.boolean atom
  all_goals exact Valid.plain rfl

private theorem supplied (h : Arguments rs formals xs start slots added) (forms : HostProducts rs)
    (decl : ∀ r ∈ rs, Nominal rs r) (types : ∀ s ∈ formals, SlotType rs ps s.ty) :
    slots.length = formals.length ∧
      ∀ (i : Nat) s, formals[i]? = some s → ∀ v, slots[i]? = some (some v) → Valid rs s.ty v := by
  induction h with
  | nil => simp
  | vacant _ _ ih =>
    specialize ih (fun s mem => types s (.tail _ mem))
    refine ⟨by simp [ih.1],?_⟩
    rintro (_|i) s hit v got
    · simp at got
    exact ih.2 i s hit v got
  | live _ head _ ih =>
    specialize ih (fun s mem => types s (.tail _ mem))
    refine ⟨by simp [ih.1],?_⟩
    rintro (_|i) s hit v got
    · cases Option.some.inj hit
      cases Option.some.inj (Option.some.inj got)
      exact suppliedValue head forms decl (types _ (.head _))
    exact ih.2 i s hit v got

theorem bound (h : Initial g q.decl xs slots m) (forms : HostProducts g.records)
    (typing : WellTyped g root n) (lookup : g.findProc? root = some q) :
    slots.size = q.decl.args.length ∧ Values g.records q.decl.args.toArray slots := by
  obtain ⟨_,args,_⟩ := h
  have member : q ∈ g.procs := List.mem_of_find?_eq_some (by simpa using lookup)
  have sig := (typing.atProc q member).1.1
  obtain ⟨len,values⟩ := supplied args forms typing.fields (fun _ mem => (Signature.formal (g:=env g q.decl n.plan) sig mem).1)
  refine ⟨by simpa using len,?_⟩
  intro i s hit v got
  apply values i s (by simpa using hit) v
  rw [Array.getElem?_toList]
  rw [CallInventory.value_eq_join] at got
  cases atSlot : slots[i]? <;> rw [atSlot] at got
  · contradiction
  exact congrArg some got

end ViveProofs.Execution.Domains
