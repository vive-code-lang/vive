-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Contracts.Consumption

/-! The outer scan maintains an ordered cursor and endpoint.
    The callee's consumption contract ensures strict advancement
    and excludes overflow. Its initial endpoint may be supplied
    by an arbitrary view operation. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Contracts
open Symbolic
namespace Scan

private def ordered (v : Lexical.Inputs) := (v 0).toNat ≤ (v 1).toNat
private def gap (v : Lexical.Inputs) := (v 1).toNat - (v 0).toNat
private def room := Term.bin .sub (.input 1) (.input 0)
private def first (_ : Lexical.Inputs) := case_ (fun _ => True) (fun xs => ordered (lane xs))

private def init : Certificate first := fun b =>
  if h : covers b.2 (fields [num 1,num 0] .any) then
    some ⟨by
      intro _ _ _ out
      rw [shaped (project out h)]
      exact Nat.zero_le _⟩
  else none

private def next (v : Lexical.Inputs) (ws : Packet) := ordered v →
  case_ (fun _ => True) (fun xs => ordered (lane xs) ∧ gap (lane xs) < gap v) ws

private theorem remaining (h : ordered v) : (room.eval v).toNat = gap v := by
  change (v 1 - v 0).toNat = (v 1).toNat - (v 0).toNat
  have := (v 1).toNat_lt
  unfold ordered at h
  rw [UInt64.toNat_sub]
  omega

private def advance (k : UInt64) := Term.bin .add (.input 0) (.lit k)

private def step : Certificate next := fun b =>
  if end_ : covers b.2 (fields [num 0] .any) then
    some ⟨by
      intro _ _ _ out _
      rw [shaped (project out end_)]
      exact True.intro⟩
  else if bad : Test.mk .equal room (.lit 0) ∈ b.1 ∧ Test.mk .different (.input 0) (.input 1) ∈ b.1 then
    some ⟨by
      intro v _ path _ inv
      have equal : (room.eval v).toNat = 0 := path _ bad.1
      have distinct : (v 0).toNat ≠ (v 1).toNat := path _ bad.2
      rw [remaining inv] at equal
      unfold gap at equal
      unfold ordered at inv
      omega⟩
  else match b.2.cell 1 with
    | some (.bin .add _ (.lit k)) =>
      if yes : covers b.2 (fields [num 1,some (advance k),x 1] .any) ∧
          0 < k.toNat ∧ Test.mk .atMost (.lit k) room ∈ b.1 then
        some ⟨by
          intro v _ path out inv
          have bound : k.toNat ≤ (room.eval v).toNat := path _ yes.2.2
          rw [remaining inv] at bound
          have := yes.2.1
          have := (v 1).toNat_lt
          rw [shaped (project out yes.1)]
          change (v 0+k).toNat ≤ (v 1).toNat ∧ (v 1).toNat-(v 0+k).toNat < gap v
          unfold gap at bound ⊢
          rw [UInt64.toNat_add]
          omega⟩
      else none
    | _ => none

def check (svc : Services) (first body : Scalar) :
    Option (Cycle 0 (law svc) first body (fun _ _ => True)) := do
  let entry ← validate svc .nil first init
  let resume := fun p => validate svc p body (reachable step)
  if after_ : ∀ p ∈ prefixes 2, (resume p).isSome then
    return {
      invariant := fun _ ws => ordered (lane ws)
      rank := fun ws => gap (lane ws)
      begins := by
        rintro args len _ _ run ok
        cases args <;> try contradiction
        exact entry.down (v := fun _ => 0) .nil run ok
      step := by
        intro args ws h _ _ run ok
        obtain ⟨p,mem,shape⟩ := offered ws 2
        exact ((resume p).get (after_ p mem)).down shape run ok h
    }
  else none

end Scan

end Contracts

end Termination

end Vive.Compiler.Correspondence.Lexical
