-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Groups
import ViveProofs.Renderer.Groups.Execution
import ViveProofs.Renderer.Optimization
import ViveProofs.Renderer.Header

/-!
# Source outcomes and a complete group of emitted scalar C workers

Optimization can change the instruction count. Every completed
original Reference run corresponds to a return of the parsed unit,
and every return of that unit is realized by the original source.
The typed intermediate matches each labeled block at the same fuel.
-/
namespace ViveProofs.Renderer.Groups
open Vive.Core Reference Native Reference.Machine
open Vive.Compiler.Rendered.Groups (Chain)
open Vive.Compiler.Optimization (observed)
open Vive.C.Scalar
open Renderer.Optimization (Inputs Completed Observation)
variable {p t : Checked} {u : Vive.C.TranslationUnit} {root symbol : String}
variable {policy : RunPolicy} {m : Memory} {store : Store} {out : Observation}

structure Initial (chain : Chain p t root symbol u) (store : Store) (args : Slots) : Prop where
  initialized : Workers.Initialized chain.image.root.proc (entrySlots chain.image.root.proc args)
  aligned : Stored chain.image.root store (entrySlots chain.image.root.proc args)

def Represents (chain : Chain p t root symbol u) (out : Observation) (ok : Bool) (dest : Store) :=
  ∃ slots, observed chain.image.root.proc.decl.args.length (.returned ok slots) = out ∧
    Stored chain.image.root dest slots ∧ Workers.SuppliedExit chain.image.root.proc ok slots

theorem optimized (chain : Chain p t root symbol u) (inputs : Inputs chain args) :
    Completed p chain.original policy args m out final ↔
      Completed chain.target.graph chain.image.root.proc policy args m out final :=
  Optimization.transfer chain (root_source chain.image) inputs

theorem source_to_c (chain : Chain p t root symbol u) (inputs : Inputs chain args)
    (init : Initial chain store args) (done : Completed p chain.original policy args m out final) :
    final = m ∧ ∃ fuel ok dest, Program.invoke u.definitions symbol fuel store = .returned ok dest ∧
      Represents chain out ok dest := by
  obtain ⟨fuel,_,ran,seen⟩ := (optimized chain inputs).mp done
  have agree := validated_result (policy := policy) (m := m) chain.image chain.target.checked.typed
    init.initialized init.aligned fuel
  rw [ran] at agree
  obtain ⟨ok,slots,dest,rfl,mem,worker,held⟩ := agree.returns
  exact ⟨mem,fuel,ok,dest,worker,slots,seen,held⟩

theorem c_to_source (chain : Chain p t root symbol u) (inputs : Inputs chain args)
    (init : Initial chain store args) (ran : Program.invoke u.definitions symbol fuel store = .returned ok dest)
    (policy : RunPolicy) (m : Memory) :
    ∃ out, Completed p chain.original policy args m out m ∧ Represents chain out ok dest := by
  have agree := validated_result (policy := policy) (m := m) chain.image chain.target.checked.typed
    init.initialized init.aligned fuel
  rw [ran] at agree
  obtain ⟨slots,done,held⟩ := agree
  exact ⟨_,(optimized chain inputs).mpr ⟨fuel,_,done,rfl⟩,slots,rfl,held⟩

theorem defined (chain : Chain p t root symbol u) (init : Initial chain store args)
    (policy : RunPolicy) (m : Memory) (fuel : Nat) : Program.invoke u.definitions symbol fuel store ≠ .undefined := by
  have agree := validated_result (policy := policy) (m := m) chain.image chain.target.checked.typed
    init.initialized init.aligned fuel
  intro invalid
  rw [invalid] at agree
  exact agree

/-- Substitution of the checked selection helper bodies applies at all
    nested calls under the supplied target profile. -/
theorem linked (checked : Vive.C.Scalar.Header.Selection.Checked profile header) :
    Program.invoke defs symbol fuel store (checked.library.link hints) = Program.invoke defs symbol fuel store := by
  rw [Renderer.Header.link_eq checked.accepted]

end ViveProofs.Renderer.Groups
