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

def Includes (law : Law) (w : Weight) (ps : Positions) :=
  ∀ {name args bit out}, law name args bit out → smaller w ps name args bit out

theorem Receipt.shrinks {rules : Rules} (one : Includes rules.law w ps) (h : c.holds rules env)
    (carried : c.carries rules.sigs ps i next) :
    w (next.value env) < w env.initial[i]! := by
  obtain ⟨r,hit,same_,rule⟩ := h
  unfold carries at carried
  split at carried
  · rename_i name eq
    obtain ⟨pos,mem,valid⟩ := List.any_eq_true.mp carried
    obtain ⟨old,new_⟩ := of_decide_eq_true valid
    simp only [Rules.reply,eq] at rule
    rw [same_] at rule
    have less := one rule pos mem
    rw [←Owned.Results.lane_value,←eq,old] at less
    simpa [new_,Atom.value,hit,before] using less
  · contradiction

def shrunk {rules : Rules} (weight : Weight) (positions : Positions) (one : Includes rules.law weight positions) (i : Nat) :
    Transfer rules (decreases (sizeAt weight i)) := fun k bs => do
  let term := Owned.Results.slot (nextBindings bs) i
  if witness : k.calls.any (Receipt.carries rules.sigs positions i term) then
    return ⟨by
      intro env valid
      obtain ⟨c,seen,verified⟩ := List.any_eq_true.mp witness
      have yes := Receipt.shrinks one (valid.calls c seen) verified
      simpa [decreases,sizeAt,term,Owned.Results.slot_value] using yes⟩
  throw "missing decreasing reply"

structure Measure where
  weight : Weight
  positions : Positions

def together (ms : List Measure) : Law := fun n args b out => ∀ m ∈ ms, smaller m.weight m.positions n args b out

def header {rules : Rules} (ms : List Measure) (ok : ∀ m ∈ ms, Includes rules.law m.weight m.positions) :
    Header rules := fun n body f => do
  match decideHeader n body f with
  | .ok proof => return proof
  | .error "unranked loop" =>
    for ⟨m,h⟩ in ms.attach do
      for i in List.range n do
        if let .ok proof := rank f (shrunk m.weight m.positions (ok m h) i) then return proof
    throw "unranked loop"
  | .error why => throw why

def draining (w : Weight) (ps : Positions) : Header ⟨permit,sigs,smaller w ps⟩ :=
  header [⟨w,ps⟩] (by intro m mem; cases List.mem_singleton.mp mem; exact fun h => h)

def measured (p : Program) (keys : List String) (names : Names safe) (ms : List Measure) :
    Names (FiniteUsing p safe (together ms)) :=
  under p keys names (together ms) (header ms (fun m mem _ _ _ _ h => h m mem))

def drains (p : Program) (keys : List String) (names : Names safe) (w : Weight) (ps : Positions) :
    Names (FiniteUsing p safe (smaller w ps)) :=
  under p keys names (smaller w ps) (draining w ps)

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination
