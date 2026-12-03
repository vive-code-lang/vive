-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Disposal.Specialization
import Vive.Core.Typing.Rules
import ViveProofs.HostEntry.Binding

/-!
# Host views and runtime types

Core's slot typing resolves each host record name to a view declaration.
Its referent is the product of the declared fields in their lexical order.
A host value can nest such records through a field or a slice.
-/

namespace ViveProofs.HostEntry
open Vive.Core Reference FrameOccupancy.Composition

/-- Source syntax distinguishes a host view from an opaque owner or a variant. -/
def HostProducts (rs : List Record) : Prop :=
  ∀ r ∈ rs, r.isHostView = true → r.isHostOwned = false ∧ r.cases.isEmpty = true

private theorem productLayout (forms : HostProducts rs) (declared : rs.find? (·.name == n) = some r)
    (view : r.isHostView = true) :
    layout rs (.named n []) = .product (r.fields.map Field.ty) := by
  obtain ⟨owned, variant⟩ := forms r (List.mem_of_find?_eq_some declared) view
  simp [layout, declared, owned, variant, Record.fieldsAt, Disposal.subst_empty, Function.comp_def]

private theorem slotType_element {elem : Vive.HostView.Element}
    (ty : Typing.SlotType rs ps (.host (.slice elem))) : Typing.SlotType rs ps (.host elem.type) := by
  cases elem <;> exact ty

private theorem shape_cons
    (head : Shaped rs (layout rs ty) v)
    (tail : Shaped rs (.product ts) (.record vs)) :
    Shaped rs (.product (ty :: ts)) (.record (v :: vs)) := by
  cases tail with
  | product len fields =>
    refine .product (by simp [len]) ?_
    intro t x hit
    rcases List.mem_cons.mp hit with h | h
    · cases h; exact head
    · exact fields t x h

private theorem shape_slice {xs : List HostInput}
    (items : Shaped rs (.product (xs.map fun _ => ty)) (.record vs)) :
    Shaped rs (.slice ty) (.slice vs.toArray 0 vs.length) := by
  cases items with
  | product len fields =>
    refine .slice ?_ (by simp)
    intro v hit
    obtain ⟨i, bound, rfl⟩ := List.getElem_of_mem (show v ∈ vs by simpa using hit)
    have inside : i < ((xs.map fun _ => ty).zip vs).length := by simp only [List.length_zip, len, Nat.min_self]; exact bound
    exact fields ty vs[i] (by simpa using (List.getElem_mem inside))

/-- A successfully bound value has the declared recursive runtime layout. -/
theorem Binding.shaped (bound : Binding rs ty x start v added) (forms : HostProducts rs)
    (declarations : ∀ r ∈ rs, Typing.Nominal rs r) (declared : Typing.SlotType rs ps ty) :
    Shaped rs (layout rs ty) v := by
  revert ps
  induction bound using Binding.rec (motive_2 := fun pairs _ values _ _ =>
    ∀ ps, (∀ pair ∈ pairs, Typing.SlotType rs ps pair.1) →
      Shaped rs (.product (pairs.map Prod.fst)) (.record values)) <;> try intro ps valid
  case word | boolean => exact .word
  case octet => exact .octet
  case integer => exact Shaped.integer _ _
  case span => exact .span
  case bytes | mutable => exact .bytes
  case text => exact .text True.intro
  case nil => exact .product rfl (by simp)
  case cons head tail ih it ps valid =>
    exact shape_cons (ih (valid _ (.head _))) (it ps (fun p h => valid p (.tail _ h)))
  case record n r inputs start values added declared arity _ ih =>
    obtain ⟨r', found, view⟩ := valid
    rw [findDecl?, List.findM?_id, declared] at found
    cases Option.some.inj found
    apply Shaped.reference
    rw [productLayout forms declared view]
    have types := (declarations r (List.mem_of_find?_eq_some declared)).2.2.2
    have items := ih r.params (fun pair h => by
      obtain ⟨f, hit, eq⟩ := List.mem_map.mp (List.of_mem_zip h).1
      have ok := types f hit
      simp only [Typing.FieldType, view, if_true] at ok
      rw [← eq]
      exact ok.2)
    rw [List.map_fst_zip (by simp [arity])] at items
    exact items
  case slice element _ ih =>
    unfold Ty.hostElement? at element
    split at element <;> cases element
    all_goals
      apply shape_slice
      have items := ih ps (fun pair h => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
        first | exact slotType_element valid | exact True.intro)
      simpa [Function.comp_def] using items

end ViveProofs.HostEntry
