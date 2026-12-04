-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.WordRank
import ViveProofs.Ownership.Termination.FirstItem

/-!
# Actual occupancy of indexed storage

Removing an occupied cell strictly decreases the number of
populated entries. The proof counts those entries directly,
including when the stored length disagrees with occupancy.
-/
namespace ViveProofs.Ownership.Termination
open Vive.Core Reference

def occupied (cells : Array (Option Value)) := (cells.toList.filter Option.isSome).length

def mass : Weight
  | some (.indexed _ xs) | some (.reference (.indexed _ xs)) => occupied xs
  | _ => 0

private theorem emptied {xs : List (Option Value)} {i : Nat} (hit : xs[i]? = some (some v)) :
    ((xs.set i none).filter Option.isSome).length + 1 = (xs.filter Option.isSome).length := by
  induction xs generalizing i with
  | nil => contradiction
  | cons head tail ih =>
    cases i with
    | zero => cases hit; simp
    | succ n =>
      have more := ih (i := n) hit
      cases head <;> simp [more]

theorem lessOccupied {xs : Array (Option Value)} {i : Nat} (hit : xs[i]?.join = some v) :
    occupied (xs.set! i none) + 1 = occupied xs := by
  have yes : xs.toList[i]? = some (some v) := by
    cases pick : xs[i]? <;> simp [pick] at hit ⊢
    exact hit
  simpa [occupied,Array.set!_eq_setIfInBounds,Array.toList_setIfInBounds] using emptied yes

theorem readMass (read : readIndexed s i = .ok (cap,cells)) : i < s.size ∧ mass s[i]! = occupied cells := by
  obtain ⟨v,live,got⟩ := Result.bind_ok read
  have value := FrameOccupancy.Composition.source_slot live
  have size : i < s.size := by
    by_cases no : i < s.size
    · exact no
    rw [getElem!_neg s i no] at value
    contradiction
  refine ⟨size,?_⟩
  rw [value]
  split at got <;> cases got <;> rfl

theorem removed (apart : i ≠ j) (ran : runOp policy slots mem (.stake i pos j) = .ok out) (yes : out.ok) :
    mass out.slots[i]! + 1 = mass slots[i]! := by
  simp only [runOp] at ran
  obtain ⟨⟨n,cells⟩,live,tail⟩ := Result.bind_ok ran
  obtain ⟨size,old⟩ := readMass live
  obtain ⟨k,_,tail⟩ := Result.bind_ok tail
  cases found : cells[k.toNat]?.join with
  | none => simp only [found,pure,Except.pure] at tail; cases tail; contradiction
  | some v =>
    simp only [found,pure,Except.pure] at tail
    cases tail
    rw [old]
    simpa [getElem!_def,Array.set!_eq_setIfInBounds,Ne.symm apart,size,mass] using lessOccupied found

theorem Turn.stake (step : Turn g q pc s dst t) (site : q.code[pc]? = some (.step (.stake i pos j) y n)) (apart : i ≠ j) :
    (dst = y ∧ mass t[i]! < mass s[i]!) ∨ (dst = n ∧ t = s) := by
  cases step with
  | jump hit | refused hit _ | reply hit _ _ => rw [site] at hit; cases hit
  | op hit ran =>
    cases Option.some.inj (hit.symm.trans site)
    rename_i out
    cases bit : out.ok with
    | false => exact .inr ⟨by simp [bit],runOp_refused ran bit⟩
    | true =>
      have advance := removed apart ran bit
      exact .inl ⟨by simp [bit],by omega⟩

def extract (q : CheckedProc) (slot i : Nat) : Effects g q (usingSlot mass slot) i :=
  match site : (q.code[i]? : Option Instr) with
  | some (.step (.stake buf _ item) y n) =>
    if fit : slot = buf ∧ buf ≠ item then
      .split y n (by intro _ _ _ turn; rw [fit.1]; exact turn.stake site fit.2)
    else .default_ _ slot q i
  | _ => .default_ _ slot q i

open Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination (Names)

def drains (names : Names (Quiet g)) (q : CheckedProc) : Proposer g q :=
  let cells := q.code.toList.filterMap fun ins => match ins with | .step (.stake i ..) .. => some i | _ => none
  let tables := cells.eraseDups.map fun slot => Effects.domain _ (extract (g := g) q slot)
  fun seen pc => falling names q seen pc <|> tables.findSome? (head names seen pc)

def ranked (names : Names (Quiet g)) (q : CheckedProc) : Proposer g q :=
  let stores := drains names q
  let words := WordBounds.propose names q
  fun seen pc => stores seen pc <|> words seen pc <|> FirstItem.propose names q seen pc

def checkWorkers (g : Checked) := supplied g (loops ranked)

end ViveProofs.Ownership.Termination
