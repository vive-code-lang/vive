-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.ObjectStorage.Indexed
import Vive.Core.Reference.Library.Execution

namespace ViveProofs.Renderer.Objects.Managed
open Vive Core
open Compiler.Rendered.ObjectStorage (Certificate Profiled initial)
open Native.ObjectC.Managed (ResultPair Agreement)
open C.Objects.Managed (Permit Output)
open C.Service (Profile)
variable {p : Checked} {u : C.TranslationUnit} {xs : List UInt64} {cfg : Profile}

abbrev Target (c : Certificate p root u symbol xs) (cfg : Profile) :=
  Profiled p c.proc u symbol xs c.fuel cfg

/-- A fixed invocation, with every source policy. The response
    tree checks all dynamic branches before issuing this result.
    Output includes the full nested contents of a returned buffer. -/
theorem worker (c : Certificate p root u symbol xs) (profile : cfg.observe = false) (policy : RunPolicy) :
    ∃ target : Target c cfg, ∃ out, ResultPair target policy (Native.ObjectC.Managed.Source.permit policy) out := by
  obtain ⟨t⟩ := c.covered cfg profile
  exact ⟨t,Native.ObjectC.Managed.original t policy⟩

/-- Recorded heap effects on *both* paths of every allocation label
    establish a matching execution in the selected source for any
    provider. The generated C's reservation order and arguments
    are read from its own operands and allocation table. -/
theorem provider (c : Certificate p root u symbol xs) (profile : cfg.observe = false) (permit : Permit) :
    ∃ target : Target c cfg, ∃ policy out, ResultPair target policy permit out := by
  obtain ⟨t⟩ := c.covered cfg profile
  exact ⟨t,Native.ObjectC.Managed.arbitrary t permit⟩

theorem terminals {a : Agreement p q defs symbol xs m fuel} (paired : ResultPair a policy permit out) :
    ∃ slots mem state, (∀ n, fuel ≤ n → Reference.Machine.exec p policy n (Reference.Machine.frame q
        (Native.ObjectC.Managed.Source.args xs)) [] m = .ok (.returned out.value.isSome slots,mem) ∧
      C.Objects.Managed.Worker.run defs a.initial permit n = some state) ∧
      slots[xs.length]? = some (out.value.map Native.ObjectC.Managed.Source.value) ∧
      state.code = (if out.value.isSome then 1 else 0) ∧ mem.attempts = state.attempts ∧
      mem.held = C.Objects.Managed.Worker.held state.world ∧ mem.held = out.credits ∧
      ∃ ids, C.Objects.Managed.Worker.observe a.initial state fuel = some (out.value,ids) ∧
        C.Objects.Managed.Worker.accounts state.world ids := by
  obtain ⟨⟨slots,mem,ran,value,attempt,held⟩,⟨state,run_,r,rfl⟩,_⟩ := paired
  exact ⟨slots,mem,state,fun _ n => ⟨Reference.Library.more ran n,C.Objects.Managed.Worker.persists run_ n⟩,
    value,r.status,attempt.trans r.attempts,held.trans r.held,held.trans r.credits,r.ids,r.read,r.coverage⟩

theorem decisions {o : Output} {a : Agreement p q defs sym xs m fuel} (paired : ResultPair a policy permit o) :
    Native.ObjectC.Managed.requests (Native.ObjectC.Managed.Source.original p q xs m fuel) (Native.ObjectC.Managed.Source.permit policy) =
      Native.ObjectC.Managed.requests (C.Objects.Managed.Worker.tree defs a.initial fuel) permit := paired.2.2

/-- An indexed family binds the same issued C unit and selected graph
    at every uint64_t value, including all out-of-range indices. -/
theorem allIndices (c : Compiler.Rendered.ObjectStorage.Indexed.Family p root u sym) (profile : cfg.observe = false)
    (policy : RunPolicy) : ∀ i, ∃ t : Target (c.get i) cfg, ∃ o, ResultPair t policy (Native.ObjectC.Managed.Source.permit policy) o :=
  fun i => worker (c.get i) profile policy

end ViveProofs.Renderer.Objects.Managed
