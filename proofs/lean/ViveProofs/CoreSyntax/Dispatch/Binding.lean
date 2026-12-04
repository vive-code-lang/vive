-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Dispatch.Blocks

/-! The cut of a selected arm. Its operands and continuation are
    read separately, so a location named with or else reaches the
    callee in its original position. A cut of grants alone transfers
    zero physical locations. A tail forwards implicit operands. -/
namespace ViveProofs.CoreSyntax.Dispatch
open Vive.Core
open Vive.Core.Check.Dispatch (expand)
open Vive.Source.Dispatch (Transfer)

def operands (args : List String) := if Call.places args = ["-"] then [] else Call.places args

theorem explicit (args yes no miss) :
    (Transfer.call args yes no miss).binding = ⟨some (operands args),Call.grants args⟩ := by
  apply Call.parse_iff.mpr
  refine ⟨true,args,.explicit,?_,rfl⟩
  unfold operands
  split
  · rename_i dash
    rw [dash]
    exact .dash
  · rename_i notDash
    cases e : Call.places args with
    | nil => exact .empty
    | cons x xs => exact .listed (List.cons_ne_nil x xs) (e ▸ notDash)

theorem binding_iff :
    (Transfer.call args yes no miss).binding.bind name locals arity = .ok xs ↔
      xs.length = arity ∧ xs = operands args := by
  rw [explicit,Call.bind_iff]
  simp [eq_comm]

theorem grants_only (only : Call.places args = []) :
    (Transfer.call args yes no miss).binding.bind name locals arity = .ok xs ↔ xs = [] ∧ arity = 0 := by
  rw [binding_iff]
  simp [operands,only]
  constructor
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

theorem tail_iff :
    (Transfer.tail bad).binding.bind name locals arity = .ok xs ↔ arity ≤ locals.length ∧ xs = locals.take arity := by
  rw [Call.bind_iff]
  change (xs.length = arity ∧ (none = some xs ∨ none = (none : Option (List String)) ∧ xs = locals.take arity)) ↔ _
  simp
  rintro rfl; rw [List.length_take]; omega

/-- The generated call is consumed directly by the ordinary elaborator. -/
theorem worker (src : Reads site.words d) (ok : expand scope p pc site = .ok out) (hit : d.targets[i]? = some name) :
    ∃ cut b, Ready scope p d cut ∧ out[2*i]? = some (test d pc site i) ∧ out[2*i+1]? = some b ∧
      b.label = armName pc i ∧ b.line.content.call? = .ok (some (invocation d pc name)) ∧
      b.line.grantCut = cut ∧ b.line.tailCall = d.transfer.isTail := by
  obtain ⟨cut,valid,layout⟩ := (expand_iff src).mp ok
  obtain ⟨t,b⟩ := pair (site := site) (pc := pc) (cut := cut) hit
  rw [←layout,Array.getElem?_toList] at t b
  exact ⟨cut,_,valid,t,b,rfl,rfl,rfl,rfl⟩

end ViveProofs.CoreSyntax.Dispatch
