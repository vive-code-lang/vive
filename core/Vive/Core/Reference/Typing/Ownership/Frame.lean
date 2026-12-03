-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Ownership.Values
import Vive.Core.Reference.Typing.Active

/-! A concrete declaration can implicitly discard exactly the stored
    shapes justified by its structural permissions. At either return,
    every resource still owned by the activation is in its formals. -/
namespace Vive.Core.Reference.Typed
open Typing Ownership

def Discards (g : Env) :=
  ∀ i, i < g.slots.size →
    (forgettable (g.slot i) ∨ (g.caller.args.length ≤ i ∧ (g.slot i).byteSource.isSome)) → Inert g.records (g.ty i)

private theorem noVariable (h : Representation rs [] (.var n)) : False := by
  rcases h with h | ⟨_,h⟩
  · contradiction
  · cases h; contradiction

private theorem host (h : t matches .var _ | .host _) (rep : Representation rs [] t) : Inert rs t := by
  cases t <;> first | contradiction | exact (noVariable rep).elim | exact inert_borrowed rfl

theorem inert_byteView (bytes : t.isByteView) : Inert rs t := by
  apply inert_borrowed
  cases t <;> first | contradiction | rfl

theorem slot_member (g : Env) (inside : i < g.slots.size) : (g.slot i,i) ∈ g.slots.toList.zipIdx := by
  apply List.mem_zipIdx_iff_getElem?.mpr
  simp [Env.slot,inside]

theorem forget_permission (boundary : Boundary g n) (bound : i < g.slots.size) (derive_ : (g.slot i).derivedForget.isSome) :
    (Duty.forget,g.ty i) ∈ n.permissions := by
  have mem := slot_member g bound
  apply boundary.2.1
  unfold declaredUses
  apply List.mem_flatMap.mpr
  refine ⟨g.slot i,?_,?_⟩
  · exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem)
  · simp [derive_,Env.ty]

theorem discards (typed : WellTyped p root n) (hit : q ∈ p.procs) (mono : q.decl.params = []) :
    Discards (env p q.decl n.plan) := by
  let g := env p q.decl n.plan
  have boundary : Boundary g n := (typed.atProc q hit).1
  obtain ⟨_,_,_,_,_,_,_,slots⟩ := boundary.1
  change Discards g
  intro i inside reason
  have mem := slot_member g inside
  obtain ⟨ty,_,_,extra⟩ := slots _ mem
  change SlotType p.records q.decl.params (g.ty i) at ty
  rw [mono] at ty
  have repr := ty.representation
  rcases reason with ok | ⟨local_,init⟩
  · simp only [forgettable,Bool.or_eq_true] at ok
    rcases ok with (derive_ | scalar) | leaf
    · apply inert_declared typed.fields typed.permissions (.inr rfl) _ repr
      exact forget_permission boundary inside derive_
    · exact inert_scalar scalar
    · exact host leaf repr
  · obtain ⟨v,src⟩ := Option.isSome_iff_exists.mp init
    simp only [if_neg (Nat.not_lt.mpr local_)] at extra
    exact inert_byteView (extra.2 v (by simp [src])).2

variable {r : Resources}

theorem Realizes.unowned (h : Realizes g f s) (light : Inert g.records (g.ty i)) (a : Asset) :
    a.slot s[i]! = 0 := by
  cases slot : s[i]! with
  | none => rfl
  | some v => exact light.value a v ((h.slot i).typed v slot)

private theorem absent (off : v.isSome = false) (a : Asset) : a.slot v = 0 := by
  cases v <;> first | rfl | contradiction

theorem Realizes.empty (h : Realizes g f s) (missing : Holds f i false) (a : Asset) : a.slot s[i]! = 0 :=
  absent (h.presence missing) a

theorem Realizes.forgettable (h : Realizes g f s) (perm : Discards g) (free : Typing.forgettable (g.slot i))
    (a : Asset) : a.slot s[i]! = 0 := by
  by_cases inside : i < s.size
  · exact h.unowned (perm i (by rwa [h.size,h.width] at inside) (.inl free)) a
  · rw [getElem!_neg s i (by omega)]; rfl

theorem Realizes.overwrite (h : Realizes g f s) (perm : Discards g) (access : Access g f op .write i)
    (normal : restoresOctets op = false) (a : Asset) : a.slot s[i]! = 0 := by
  simp only [Access,normal,Bool.false_eq_true,↓reduceIte] at access
  rcases access.2 with (can | missing) | ⟨_,taken⟩
  · exact h.forgettable perm can a
  · exact h.empty missing a
  · split at taken
    · rename_i parent lookup
      have cell := h.slot i
      simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, lookup, Option.getD_some] at cell
      have state := cell.present (by simp)
      cases eq : s[i]! <;> first | rfl | simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at eq; rw [eq] at state; contradiction
    · contradiction

def PublicOnly (d : Proc) (slots : Slots) := ∀ (a : Asset) i, d.args.length ≤ i → a.slot slots[i]! = 0

theorem Realizes.publicOnly (h : Realizes g f s) (perm : Discards g) (exit_ : Returns g f ok) :
    PublicOnly g.caller s := by
  intro a i bound
  by_cases inside : i < g.slots.size
  · have row := exit_ _ (slot_member g inside)
    simp only [if_neg (Nat.not_lt.mpr bound)] at row
    rcases row with allowed | init | off
    · exact h.unowned (perm i inside (.inl allowed)) a
    · exact h.unowned (perm i inside (.inr ⟨bound,init⟩)) a
    · exact h.empty off a
  · rw [getElem!_neg s i (by rwa [h.size,h.width])]; rfl

theorem Active.publicOnly (h : Active p root n policy q input pc slots) (typed : WellTyped p root n)
    (mono : q.decl.params = []) (last : q.code[pc]? = some (.ret ok)) : PublicOnly q.decl slots := by
  have state := local_rule typed h.position.reached last
  cases state with
  | ret rule => exact h.physical.publicOnly (discards typed (reachable_typed typed h.position.reached).1 mono) rule

end Vive.Core.Reference.Typed
