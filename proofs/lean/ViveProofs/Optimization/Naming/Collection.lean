-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Inventory
import ViveProofs.Optimization.Naming.Index

/-! Instruction effects in source order in the actual CFG inventory. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
/-- Preflight coordinates observe registers without changing either exit. -/
theorem windowWrites (ws : List CallWindow) (e : SiteEffects) :
    (ws.foldl SiteEffects.window e).success = e.success ∧ (ws.foldl SiteEffects.window e).refusal = e.refusal := by
  apply List.foldlRecOn (motive:=fun (s : SiteEffects) => s.success = e.success ∧ s.refusal = e.refusal) ws _ (b:=e) ⟨rfl,rfl⟩
  intro s h w _
  unfold SiteEffects.window
  cases w.start <;> cases w.count <;> exact h

def atPC (deferred : Nat → Bool) (code : Array Vive.Core.Instr) (live : Array Bool) (ret : Vive.Core.Instr → List Nat)
    (clean : Thunk (List Nat)) (calls : Signatures) (retained : String → List Nat) (pc : Nat) :=
  if live[pc]?.getD false then footprint deferred pc code[pc]! (ret code[pc]!) clean calls retained else {}

theorem collected (code : Array Vive.Core.Instr) :
    (collect deferred code live ret clean calls retained).1.toList =
      (List.range code.size).map (atPC deferred code live ret clean calls retained) := by
  unfold collect
  dsimp only
  apply foldInvariant (P:=fun n (s : Array SiteEffects × Preds) =>
    s.1.toList = (List.range n).map (atPC deferred code live ret clean calls retained))
  · simp
  intro pc bound q ih
  obtain ⟨es,edges⟩ := q
  dsimp only at ih
  simp only [List.range_succ,List.map_append,List.map_singleton,atPC,getElem!_pos code pc bound]
  cases live[pc]?.getD false <;> simp [ih]

end ViveProofs.Optimization.Naming
