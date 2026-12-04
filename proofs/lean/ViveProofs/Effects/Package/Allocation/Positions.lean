-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.ABI.Split
import ViveProofs.Surface.Layout.Contracts.Typed
import Vive.Core.Result

/-! Shared exit positions retain nominal types. Remapping each
    constraint and enclosing guard is equivalent to checking the
    gathered result vector at logical indices. -/
namespace ViveProofs.Effects.Package.Allocation
open Vive.Surface Vive.Surface.Package.Allocation
open Vive.Core.Result (bind_ok)

open Vive.Surface.Package.Plan (Output Both Lane reusable)
open Vive.Compiler.Package (WordContract)
open ViveProofs.Packages.Refinements (accepts_iff)
open ViveProofs.Surface.Layout.Contracts (Values word)

theorem reuse_iff :
    reusable plan current name ty = some pos ↔
      ∃ old, plan.homes[name]? = some old ∧ (old.type == ty) ∧ old.owner ∉ current ∧ old.position = pos := by
  simp [reusable,Option.bind_eq_some,Std.HashMap.mem_iff_contains,and_assoc]

/-- Gather the active output's words in their logical order. Physical
    indices can be noncontiguous when alternate exits share storage. -/
def gather (out : Output) (vals : Values) := out.lanes.map (word vals ·.index)

private theorem gathered {out : Output} (h : i < out.lanes.size) :
    word (gather out v) i = word v out.lanes[i]!.index := by
  unfold word gather
  rw [Array.getElem?_map,Array.getElem?_eq_getElem h,getElem!_pos out.lanes _ h]
  rfl

def Covered (r : WordContract) (width : Nat) :=
  r.slot < width ∧ ∀ g ∈ r.guards, g.1 < width

theorem placed_iff {out : Output} (fits : Covered r out.lanes.size) :
    (out.place r).accepts vals ↔ r.accepts (gather out vals) := by
  rw [accepts_iff, accepts_iff]
  have guards :
      (∀ g ∈ (out.place r).guards, word vals g.1 = some g.2.toUInt64) ↔
        ∀ g ∈ r.guards, word (gather out vals) g.1 = some g.2.toUInt64 := by
    simp only [Output.place,List.forall_mem_map]
    constructor <;> intro h g mem
    · rw [gathered (fits.2 g mem)]
      exact h _ mem
    · rw [←gathered (fits.2 g mem)]
      exact h _ mem
  change ((∀ g ∈ (out.place r).guards, word vals g.1 = some g.2.toUInt64) →
    ∃ w, word vals out.lanes[r.slot]!.index = some w ∧ r.contains w.toNat w.toNat) ↔
    ((∀ g ∈ r.guards, word (gather out vals) g.1 = some g.2.toUInt64) →
      ∃ w, word (gather out vals) r.slot = some w ∧ r.contains w.toNat w.toNat)
  rw [guards,gathered fits.1]

theorem placed_all {out : Output} {rows : Array WordContract} (fits : ∀ r ∈ rows, Covered r out.lanes.size) :
    (rows.map out.place).all (·.accepts vals) ↔ rows.all (·.accepts (gather out vals)) := by
  rw [Array.all_eq_true_iff_forall_mem,Array.all_eq_true_iff_forall_mem]
  constructor
  · exact fun h r mem => (placed_iff (fits r mem)).mp (h _ (Array.mem_map.mpr ⟨r,mem,rfl⟩))
  · intro h q mem
    obtain ⟨r,hit,rfl⟩ := Array.mem_map.mp mem
    exact (placed_iff (fits r hit)).mpr (h _ hit)

end ViveProofs.Effects.Package.Allocation
