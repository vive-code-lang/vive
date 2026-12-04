-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination.Check

/-!
# Progress supplied by a returned collection

A reply law identifies pairs of public positions whose value
decreased under a chosen measure. At a backedge, a receipt
connects a captured header binding to its replacement from
one such reply. The rank measures that binding directly.
Both the source argument and restored result are checked by
their terms in the authored protocol.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination

open Core Reference Marked Paths
open Vive.Analysis (Infinite)

abbrev Weight := Option Value → Nat
abbrev Positions := String → Bool → List (Nat × Nat)

def smaller (weight : Weight) (positions : Positions) : Law :=
  fun name args ok slots => ∀ p ∈ positions name ok, weight slots[p.2]! < weight args[p.1]!

def sizeAt (weight : Weight) (i : Nat) (s : Slots) := weight s[i]!

def Receipt.carries (sigs : Contracts) (positions : Positions) (i : Nat) (next : Atom) (c : Receipt) : Bool :=
  match c.target with
  | .procedure n =>
    (positions n c.ok).any fun p =>
      decide (Owned.Results.lane (inputs sigs c.target c.bindings) p.1 = .input i ∧ next = .reply c.index p.2)
  | _ => false

variable {w : Weight} {ps : Positions} {sigs : Contracts} {c : Receipt}

theorem Receipt.shrinks (h : c.holds ⟨permit,sigs,smaller w ps⟩ env) (carried : c.carries sigs ps i next) :
    w (next.value env) < w env.initial[i]! := by
  obtain ⟨r,hit,same_,rule⟩ := h
  unfold carries at carried
  split at carried
  · rename_i name eq
    obtain ⟨pos,mem,valid⟩ := List.any_eq_true.mp carried
    obtain ⟨old,new_⟩ := of_decide_eq_true valid
    simp only [Rules.reply,eq] at rule
    rw [same_] at rule
    have less := rule pos mem
    rw [←Owned.Results.lane_value,←eq,old] at less
    simpa [new_,Atom.value,hit,before] using less
  · contradiction

def shrunk (weight : Weight) (positions : Positions) (i : Nat) :
    Transfer ⟨permit,sigs,smaller weight positions⟩ (decreases (sizeAt weight i)) := fun k bs => do
  let term := Owned.Results.slot (nextBindings bs) i
  if witness : k.calls.any (Receipt.carries sigs positions i term) then
    return ⟨by
      intro env valid
      obtain ⟨c,seen,verified⟩ := List.any_eq_true.mp witness
      have yes := Receipt.shrinks (valid.calls c seen) verified
      simpa [decreases,sizeAt,term,Owned.Results.slot_value] using yes⟩
  throw "missing decreasing reply"

def draining (w : Weight) (ps : Positions) : Header ⟨permit,sigs,smaller w ps⟩ := fun n body f => do
  match decideHeader n body f with
  | .ok ok => return ok
  | .error "unranked loop" =>
    for i in List.range n do
      if let .ok proof := rank f (shrunk w ps i) then return proof
    throw "unranked loop"
  | .error why => throw why

def drains (p : Program) (keys : List String) (names : Names safe) (w : Weight) (ps : Positions) :
    Names (FiniteUsing p safe (smaller w ps)) :=
  under p keys names (smaller w ps) (draining w ps)

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination
