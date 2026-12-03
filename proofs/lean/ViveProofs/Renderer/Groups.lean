-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Groups
import ViveProofs.Renderer.Groups.Unit
import ViveProofs.Renderer.Product.Group
import ViveProofs.Renderer.Optimization
import ViveProofs.Renderer.Header

/-!
# Source outcomes and a complete group of emitted scalar C workers

Optimization can change the instruction count. Every completed
original Reference run corresponds to a return of the parsed unit,
and every return of that unit is realized by the original source.
Each labeled block advances the typed intermediate by one or two
instructions, according to the checked mode and actual block.
-/
namespace ViveProofs.Renderer.Groups
open Vive.Core Reference Native Reference.Machine
open Vive.Compiler.Rendered.Groups (Chain Mode)
open Vive.Compiler.Optimization (observed)
open Vive.C.Scalar
open Renderer.Optimization (Inputs Completed Observation)
variable {p t : Checked} {u : Vive.C.TranslationUnit} {root symbol : String}
variable {mode : Mode}
variable {policy : RunPolicy} {m : Memory} {store : Store} {out : Observation}

structure Initial (chain : Chain p t root symbol u mode) (store : Store) (args : Slots) : Prop where
  initialized : Workers.Initialized chain.image.root.proc (entrySlots chain.image.root.proc args)
  aligned : Stored chain.image.root store (entrySlots chain.image.root.proc args)

def Represents (chain : Chain p t root symbol u mode) (out : Observation) (ok : Bool) (dest : Store) :=
  ∃ slots, observed chain.image.root.proc.decl.args.length (.returned ok slots) = out ∧
    Stored chain.image.root dest slots ∧ Workers.SuppliedExit chain.image.root.proc ok slots

theorem optimized (chain : Chain p t root symbol u mode) (inputs : Inputs chain args) :
    Completed p chain.original policy args m out final ↔
      Completed chain.target.graph chain.image.root.proc policy args m out final :=
  Optimization.transfer chain (root_source chain.image) inputs

theorem within (chain : Chain p t root symbol u mode) (init : Initial chain store args) (fuel : Nat) :
    ∃ n, fuel ≤ n ∧ n ≤ fuel*mode.width ∧ Agreement chain.image m
      (exec chain.target.graph policy n (frame chain.image.root.proc args) [] m)
      (Program.invoke u.definitions symbol fuel store) := by
  cases mode with
  | single =>
    exact ⟨fuel,by omega,by simp [Mode.width],
      validated_result chain.image chain.target.checked.typed init.initialized init.aligned fuel⟩
  | paired =>
    exact Product.validated_result chain.image chain.target.checked.typed init.initialized init.aligned fuel

theorem source_to_c (chain : Chain p t root symbol u mode) (inputs : Inputs chain args)
    (init : Initial chain store args) (done : Completed p chain.original policy args m out final) :
    final = m ∧ ∃ fuel ok dest, Program.invoke u.definitions symbol fuel store = .returned ok dest ∧
      Represents chain out ok dest := by
  obtain ⟨fuel,_,ran,seen⟩ := (optimized chain inputs).mp done
  obtain ⟨n,lower,_,agree⟩ := within (policy := policy) (m := m) chain init fuel
  rw [Library.more ran lower] at agree
  obtain ⟨ok,slots,dest,rfl,mem,worker,held⟩ := agree.returns
  exact ⟨mem,fuel,ok,dest,worker,slots,seen,held⟩

theorem c_to_source (chain : Chain p t root symbol u mode) (inputs : Inputs chain args)
    (init : Initial chain store args) (ran : Program.invoke u.definitions symbol fuel store = .returned ok dest)
    (policy : RunPolicy) (m : Memory) :
    ∃ out, Completed p chain.original policy args m out m ∧ Represents chain out ok dest := by
  obtain ⟨n,lower,_,agree⟩ := within (policy := policy) (m := m) chain init fuel
  rw [ran] at agree
  obtain ⟨slots,done,held⟩ := agree
  exact ⟨_,(optimized chain inputs).mpr ⟨n,_,done,rfl⟩,slots,rfl,held⟩

theorem defined (chain : Chain p t root symbol u mode) (init : Initial chain store args)
    (policy : RunPolicy) (m : Memory) (fuel : Nat) : Program.invoke u.definitions symbol fuel store ≠ .undefined := by
  obtain ⟨n,lower,_,agree⟩ := within (policy := policy) (m := m) chain init fuel
  intro invalid
  rw [invalid] at agree
  exact agree

/-- Substitution of the checked selection helper bodies applies at all
    nested calls under the supplied target profile. -/
theorem linked (checked : Vive.C.Scalar.Header.Selection.Checked profile header) :
    Program.invoke defs symbol fuel store (checked.library.link hints) = Program.invoke defs symbol fuel store := by
  rw [Renderer.Header.link_eq checked.accepted]

end ViveProofs.Renderer.Groups
