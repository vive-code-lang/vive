-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Authored.Scope
import ViveProofs.CoreSyntax.Linked.Ordinary
import ViveProofs.CoreSyntax.Resolved.Slots

/-! The physical locals clause collects the names of decoded
    slots, including when several clauses precede the body. -/
namespace ViveProofs.CoreSyntax.StorageOp.Authored
open Vive.Core
open Vive.Frontend.Body
open Result (bind_ok)

private theorem slots (scope : TypeScope)
    (h : List.mapM (Vive.Frontend.Header.slot scope.resolve ps loc) ws = .ok xs) : SlotNames xs := by
  intro s m _
  obtain ⟨_,_,ok⟩ := ((Linked.mapped _ _ h).2 _).mp m
  obtain ⟨_,_,_,_,_,_,_,_,name,_,_,rfl⟩ := (Resolved.slot_iff scope).mp ok
  exact name.1

theorem declared (scope : TypeScope) (ok : SlotNames r.locals.toList)
    (h : declare scope.resolve r loc ws = .ok next) : next.proc = r.proc ∧ SlotNames next.locals.toList := by
  unfold declare at h
  obtain ⟨_,extra,h⟩ := bind_ok h
  obtain ⟨_,_,xs⟩ := bind_ok (Linked.problem_iff.mp extra)
  have valid := slots scope xs
  obtain ⟨⟨_,_⟩,loop,h⟩ := bind_ok h
  cases h
  refine ⟨rfl,?_⟩
  let Inv := fun x : MProd (Array Slot) (Std.HashSet String) => SlotNames x.fst.toList
  apply Body.forIn_members (inv := Inv) ok _ loop
  intro x m state previous tr op
  dsimp only at op
  split at op
  · cases op
  cases op
  simp only [Inv]
  simpa using previous.push (s := {x with live := false}) (valid x m)

end ViveProofs.CoreSyntax.StorageOp.Authored
