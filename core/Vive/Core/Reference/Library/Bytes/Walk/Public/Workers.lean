-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Walk.Public.Cases

/-! Symbolic results for the three possible ordinary callees. Each
    summary is proved against the worker selected at its actual call. -/
namespace Vive.Core.Reference.Library.Bytes.Walk.Public
open Adapter

private def body (k : Branch) (c : Walk.Certificate p q) : Summary (env k) p (entry (env k) q input) 0 where
  ok := k.reason != .trap
  out := output k.reason
  final := 1
  cost := c.cost
  guardOnly := false
  preflight := by intro h; contradiction
  returns x := by
    obtain ⟨ok,values⟩ := finish x.val k.reason
    have e : x.val.answer k.reason = x.val.result := by rw [←reason x]; rfl
    rw [e] at ok values
    dsimp only [env]
    rw [ok,values]
    exact c.executes x.val

private def probe (r : Request) : Access.Probe := ⟨r.policy,r.final,r.view,0,201⟩

private def storeSlots (v : Sym) : Frame := #[obj,lit 0,lit 201,v]

private theorem store_result (x : Input k) :
    Access.Operation.store.answer (probe x.val) =
      ⟨k.room,if k.room then 201 else 7,if k.room then updated x.val else x.val.final⟩ := by
  have fits : (probe x.val).storable = k.room := by
    simpa [Access.Probe.storable,probe,x.val.external] using room x
  simp only [Access.Operation.answer,fits]
  cases k.room <;> rfl

private def store (k : Branch) (c : Access.Operation.Certificate p q .store) :
    Summary (env k) p (entry (env k) q (storeSlots .vacant)) 1 where
  ok := k.room
  out := storeSlots (lit (if k.room then 201 else 7))
  final := if k.room then 2 else 1
  cost := ⟨c.cost.fixed,0⟩
  guardOnly := false
  preflight := by intro h; contradiction
  returns x := by
    have eval := c.exec (probe x.val) (Nat.le_refl _)
    dsimp only at eval ⊢
    rw [store_result] at eval
    simp only [Cost.bound,Nat.zero_mul,Nat.add_zero]
    have memory : (env k x).memory (if k.room then 2 else 1) = if k.room then updated x.val else x.val.final := by
      split <;> rfl
    rw [memory]
    exact eval

private def length (k : Branch) (c : Access.Operation.Certificate p q .length) :
    Summary (env k) p (entry (env k) q #[obj,.vacant]) 2 where
  ok := true
  out := #[obj,arg .length]
  final := 2
  cost := ⟨c.cost.fixed,0⟩
  guardOnly := false
  preflight := by intro h; contradiction
  returns x := by
    dsimp only
    simp only [Cost.bound,Nat.zero_mul,Nat.add_zero]
    exact c.exec {probe x.val with mem := updated x.val} (Nat.le_refl _)

def worker (p : Checked) (k : Branch) : Summarize (env k) p := fun q args m => do
  if h : args = input ∧ m = 0 then return h.1 ▸ h.2 ▸ body k (← Walk.certify? p q)
  if h : args = storeSlots .vacant ∧ m = 1 then return h.1 ▸ h.2 ▸ store k (← Access.Operation.store.certify? p q)
  if h : args = #[obj,.vacant] ∧ m = 2 then return h.1 ▸ h.2 ▸ length k (← Access.Operation.length.certify? p q)
  none

end Vive.Core.Reference.Library.Bytes.Walk.Public
