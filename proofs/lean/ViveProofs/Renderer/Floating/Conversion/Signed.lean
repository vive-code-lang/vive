-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Signed
import ViveProofs.Renderer.Floating.Group.Worker

/-!
# VC-007 · Compiling the signed integer conversion

The checked instruction tree gives the integer value. The typed
worker preserves the reinterpreted signed slot during conversion.
The two executions agree on every bit in the result object.
-/

namespace ViveProofs.Renderer.Floating.Conversion

open Vive.Core Reference
open Vive.Compiler.Correspondence.Conversion
open Vive.C.Floating (Platform carrier)
open Vive.IEEE (Precision Raw)
open Native.FloatingC.Group (Image)
open Arithmetic.Conversion
open Arithmetic.Floating (IntegerBits signedConvert signedConvert_iff)
open Vive.Compiler.Correspondence.SignedWord (integer)

def SignedRun (c : Image g name sym unit) (policy : RunPolicy) (m : Memory) (host : Platform)
    (x : UInt64) (bits : Raw p) :=
  let args := unary (.word x)
  let fuel := c.proc.code.size
  ∃ out store, Machine.exec g policy fuel (Machine.frame c.proc args) [] m = .ok (.returned true out,m) ∧
    out[1]! = some (.fp p bits) ∧ Group.observe c host args fuel = .returned true store ∧
    store 1 = some ⟨carrier p,some bits.toNat,true⟩

variable {c : Image g name sym unit} {p : Precision}

theorem signed_compiled (spec : Implements c.proc (signed p)) (x : UInt64)
    (one : c.singleResult) (host : Group.Requires c platform) :
    SignedRun c policy m platform x (signedConvert p x) := by
  have ar := arity spec.interface
  have args : Group.Arguments c (unary (.word x)) := by
    refine ⟨supply spec.interface rfl .word,?_⟩
    intro i slot n hit _
    change c.proc.decl.args[i]? = some slot at hit
    have roles := congrArg (fun ps : List (Ty × Bool) => ps[i]?) spec.interface
    have bound := (List.getElem?_eq_some_iff.mp hit).1
    have two : i = 0 ∨ i = 1 := by omega
    rcases two with rfl | rfl <;> simp [hit,signed,parameter] at roles <;> rw [roles.1] <;> trivial
  obtain ⟨out,ran,written⟩ := signed_result (extra:=0) (p:=g) (policy:=policy) (m:=m) spec x
  rw [Nat.zero_add] at ran
  obtain ⟨_,store,returned,here,_⟩ := (Group.issued_unique c one args host _).of_return ran
  refine ⟨out,store,ran,written,returned,?_⟩
  have inside : 1 < c.root.worker.params.length := by rw [Group.count,ar]; decide
  obtain ⟨_,value,rep⟩ := here.parameter (getElem?_pos c.root.worker.params 1 inside)
  rw [CallInventory.value_eq_join] at written
  let b := signedConvert p x
  obtain ⟨kind,holds⟩ := rep (.fp p b) ⟨carrier p,b.toNat⟩ (Option.join_eq_some.mp written) rfl
  rw [value,holds,kind]
  rfl

/-- At the original worker's instruction bound both executions succeed
    with exactly the nearest-even bits, including positive zero. -/
theorem signed_iff (spec : Implements c.proc (signed p)) (x : UInt64)
    (one : c.singleResult) (host : Group.Requires c platform) :
    SignedRun c policy m platform x bits ↔ IntegerBits p (integer x) bits := by
  have actual := signed_compiled (policy:=policy) (m:=m) spec x one host
  rw [←signedConvert_iff]
  constructor
  · rintro ⟨out,_,ran,written,_⟩
    obtain ⟨_,_,same,exact_,_⟩ := actual
    rw [ran] at same
    cases same
    rw [written] at exact_
    cases exact_
    rfl
  · intro same
    rw [←same]
    exact actual

end ViveProofs.Renderer.Floating.Conversion
