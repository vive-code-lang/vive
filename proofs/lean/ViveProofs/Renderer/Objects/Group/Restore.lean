-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Group.Gather

namespace ViveProofs.Renderer.Objects.Group
open Vive Core Reference Native ObjectC.Group
open ObjectC.Machine (Match Store Cells)
variable {p : Checked} {u : C.TranslationUnit} {f g : Member p u} {site : C.Scalar.Invocation} {req xs : List Nat}
variable (e : Edge f g req site xs y n) {s t : Slots} {c out : Cells} {i : Nat}

private def puts (i : Nat) (row : Native.Argument × Nat) := row.1.slot == i && row.1.writes

private theorem source (bound : i < s.size) :
    (Transfers.leave s t e.plan)[i]? =
      some (match e.plan.zipIdx.find? (puts i) with | none => s[i] | some (_,j) => t[j]!) := by
  rw [Transfers.leave,Array.getElem?_ofFn]
  simp only [dif_pos bound]
  unfold puts
  cases e.plan.zipIdx.find? _ <;> rfl

private theorem target (bound : i < c.size) :
    (C.Objects.Group.restore c out (e.plan.map route))[i]? =
      some (match e.plan.zipIdx.find? (puts i) with | none => c[i] | some (_,j) => out[j]!) := by
  rw [C.Objects.Group.restore,Array.getElem?_ofFn]
  simp only [dif_pos bound,List.zipIdx_map,List.find?_map]
  change some (match (e.plan.zipIdx.find? (puts i)).map (Prod.map route id) with
    | some (_,j) => out[j]! | none => c[i]) = _
  cases e.plan.zipIdx.find? (puts i) <;> rfl

theorem regain (input : prepareCall s xs [] = .ok (some (Transfers.enter s e.plan,parents)))
    (retained : Transfers.Holds (Transfers.demands xs e.plan) (Transfers.enter s e.plan) t)
    (caller : Match (f.scope req) base m s c) (callee : Match (g.scope req) base m t out) :
    Match (f.scope req) base m (restoreArgs (moveArgs s xs) xs (restoreParents parents t))
      (C.Objects.Group.restore c out (e.plan.map route)) := by
  rw [←e.input.leave input retained]
  refine ⟨by simp [Transfers.leave,caller.width],by simp [C.Objects.Group.restore,caller.size],?_⟩
  intro i v hit
  have bound : i < s.size := by simpa [Transfers.leave] using (Array.getElem?_eq_some_iff.mp hit).1
  have lim : i < c.size := by rwa [caller.size,←caller.width]
  rw [source e bound] at hit
  rw [target e lim]
  cases put : e.plan.zipIdx.find? (puts i) <;> simp only [put,Option.some.injEq] at hit ⊢
  case none =>
    obtain ⟨x,got,same⟩ := caller.has (i := i) (by rw [getElem?_pos s i bound,hit])
    exact ⟨x,by simpa [lim] using got,same⟩
  case some pair =>
    obtain ⟨a,j⟩ := pair
    have focus := List.find?_some put
    change (a.slot == i && a.writes) = true at focus
    have dest : a.slot = i := eq_of_beq (Bool.and_eq_true_iff.mp focus).1
    have pos := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some put)
    rw [CallInventory.value_eq_join] at hit
    obtain ⟨x,got,same⟩ := callee.has (Option.join_eq_some.mp hit)
    refine ⟨x,by simp [getElem!_def,got],?_⟩
    have k := (e.fit pos).1
    rw [dest] at k
    rw [k]; exact same

end ViveProofs.Renderer.Objects.Group
