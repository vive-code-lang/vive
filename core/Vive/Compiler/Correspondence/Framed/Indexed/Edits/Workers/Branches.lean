-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Route

/-! A cell admits only zero. When an earlier cell admitted a saved
    subscript, another cell at the same subscript cannot refuse. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
open Core Reference

private def known (mode : Mode) (arg : Arg) (seen : List Arg) : Option Bool :=
  if mode = .single then
    match arg with
    | .lit i => some (decide (i < 1))
    | .reg _ => if arg ∈ seen then some true else none
  else none

private def entered (mode : Mode) (arg : Arg) (seen : List Arg) : List Arg :=
  if mode = .single then arg :: seen else seen

def branches (path : Path) (seen : List Arg := []) : List (Option Nat) :=
  match path with
  | [] => [none]
  | .field .. :: rest => branches rest seen
  | .cell arg mode :: rest =>
    let hits := branches rest (entered mode arg seen)
    match known mode arg seen with
    | some true => hits
    | some false => [some rest.length]
    | none => some rest.length :: hits

theorem Storage.one (shape : Storage .single v) (k : UInt64) :
    (Mode.single.read? v k.toNat).isSome = decide (k < 1) := by
  cases shape with
  | @single item =>
    simp only [UInt64.lt_iff_toNat_lt]
    change (#[item][k.toNat]?).isSome = decide (k.toNat < 1)
    cases k.toNat <;> simp

private def Passed (u : Numbers) (seen : List Arg) := ∀ k ∈ seen, decide (u.value k < 1) = true

private theorem Storage.known (h : Storage m v) (prior : Passed u seen) (test : known m arg seen = some ok) :
    (m.read? v (u.value arg).toNat).isSome = ok := by
  unfold Workers.known at test
  split at test <;> try contradiction
  subst m
  rw [h.one]
  cases arg with
  | lit _ => exact Option.some.inj test
  | reg k =>
    dsimp only at test
    split at test <;> try contradiction
    exact (prior _ ‹_›).trans (Option.some.inj test)

private theorem Fits.visit (hit : Fits u miss path v) (prior : Passed u seen) : miss ∈ branches path seen := by
  induction hit generalizing seen with
  | leaf done => simp [branches,done]
  | field _ _ ih => exact ih prior
  | @hit m r arg x rest table pos _ ih =>
    have passed : Passed u (entered m arg seen) := by
      unfold entered
      split
      · subst m
        exact List.forall_mem_cons.mpr ⟨by rw [←table.one,pos]; rfl,prior⟩
      · exact prior
    cases test : known m arg seen with
    | none => simpa [branches,test] using List.mem_cons_of_mem (some rest.length) (ih passed)
    | some yes =>
      have same := table.known prior test
      rw [pos] at same
      cases same
      simpa [branches,test] using ih passed
  | @absent m r arg rest table pos fail =>
    cases test : known m arg seen with
    | none => simp [branches,test,fail]
    | some no =>
      have same := table.known prior test
      rw [pos] at same
      cases same
      simp [branches,test,fail]

theorem Fits.branch (ok : Fits u miss path v) : miss ∈ branches path := ok.visit (by simp [Passed])

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
