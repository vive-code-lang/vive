-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Relocation.Parameters
import ViveProofs.Scheduling.Lexical.Host.Binding

namespace ViveProofs.Scheduling.Lexical.Host.Relocation
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical
open Borrowed (Formals Formal)

private theorem host_one (a : Formal) :
    Host.supply (k+i) a x = (Host.supply i a x).map (Prod.map (actual (k+·)) id) := by
  unfold Host.supply; split <;> first | rfl | (cases a <;> cases x <;> simp_all)

theorem host_supply (params : Formals) :
    supplyAll (k+i) params xs = (supplyAll i params xs).map (Prod.map (List.map (actual (k+·))) id) := by
  induction params generalizing i xs with
  | nil => cases xs <;> rfl
  | cons a params ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [supplyAll,host_one]
      cases Host.supply i a x with
      | none => rfl
      | some pair =>
        obtain ⟨v,bs⟩ := pair
        simp only [Option.map,Prod.map,id_eq,bind,Option.some_bind,Nat.add_assoc,ih]
        cases supplyAll (i+bs.size) params xs <;> rfl

theorem host_start (data : Array (Array UInt8)) (params : Formals) (xs : List HostInput) :
    let x := prepend (data.map ByteArray.mk)
    Host.start data params xs = (Host.start #[] params xs).map (Prod.map (List.map (actual x.index)) x.mem) := by
  unfold Host.start
  rw [show supplyAll data.size params xs = _ from host_supply (k := data.size) (i := 0) params]
  simp only [Array.size_empty,prepend,Array.size_map]
  cases supplyAll 0 params xs with
  | none => rfl
  | some p => obtain ⟨_,_⟩ := p; simp [Prod.map]

end ViveProofs.Scheduling.Lexical.Host.Relocation
