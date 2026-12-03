-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Hosted
import ViveProofs.Renderer.Hosted.Replay
import ViveProofs.Renderer.Optimization

/-!
# Stateful external word providers and emitted scalar C

The optimizer checks the selected source against a typed graph. Its
provider contract follows from the common host interface and the
declared publication rules. The worker group executes the actual C
definitions, including the parsed foreign adapters. Finite runs in
both directions have the same host state and public observations.
-/
namespace ViveProofs.Renderer.Hosted
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Host)
open Vive.Compiler.Rendered.Hosted (Certified)
open Vive.Compiler.Optimization (Outcome observed)
open ScalarC.Hosted
open Renderer.Optimization (Inputs Observation)
variable {src tgt : Checked} {u : Vive.C.TranslationUnit} {root symbol : String}
variable {ds : Option (List String)} {policy : RunPolicy} {m : Memory} {store : Store} {obs : Observation}
variable {h : Host σ} {st final : σ}

structure Initial (c : Certified src tgt root symbol u ds) (store : Store) (args : Slots) : Prop where
  initialized : Workers.Initialized c.chain.image.root.proc (entrySlots c.chain.image.root.proc args)
  aligned : Groups.Stored c.chain.image.root store (entrySlots c.chain.image.root.proc args)

def Represents (c : Certified src tgt root symbol u ds) (out : Observation) (ok : Bool) (dest : Store) :=
  ∃ slots, observed c.chain.image.root.proc.decl.args.length (.returned ok slots) = out ∧ Published c.chain.image ok slots dest

abbrev Original (src : Checked) (root : String) (policy : RunPolicy) (h : Host σ) :=
  Outcome src root policy (oracle (catalog src) h)

abbrev Linked (u : Vive.C.TranslationUnit) (sym : String) (store : Store) (h : Host σ) :=
  Run u h (Program.start u.definitions sym store)

theorem comparable (c : Certified src tgt root symbol u ds) (inputs : Inputs c.chain args)
    (host : Supplies (catalog src) h) :
    Original src root policy h args m st obs endMem final ↔
      Outcome c.chain.target.graph root policy (oracle (catalog src) h) args m st obs endMem final :=
  c.chain.optimization.outcomes (c.chain.optimization.requires_of c.chain.selected inputs (supplies_values c.covered host))

theorem source_to_c (c : Certified src tgt root symbol u ds) (inputs : Inputs c.chain args)
    (init : Initial c store args) (host : Supplies (catalog src) h)
    (source : Original src root policy h args m st obs endMem final) :
    endMem = m ∧ ∃ ok dest, Linked u symbol store h st ok dest final ∧ Represents c obs ok dest := by
  obtain ⟨_,_,found,ran,seen⟩ := (comparable c inputs host).mp source
  cases Option.some.inj ((Groups.root_source c.chain.image).symm.trans found)
  have typed := c.chain.target.checked.typed
  have initial := Groups.initial_frame (m := m) (policy := policy) c.chain.image typed init.initialized init.aligned
  obtain ⟨ok,slots,dest,rfl,same,run,pub⟩ := realized typed host ran initial
  exact ⟨same,ok,dest,run,slots,seen,pub⟩

theorem c_to_source (c : Certified src tgt root symbol u ds) (inputs : Inputs c.chain args)
    (init : Initial c store args) (host : Supplies (catalog src) h) (run : Linked u symbol store h st ok dest final)
    (policy : RunPolicy) (m : Memory) :
    ∃ obs, Original src root policy h args m st obs m final ∧ Represents c obs ok dest := by
  have typed := c.chain.target.checked.typed
  have initial := Groups.initial_frame (m := m) (policy := policy) c.chain.image typed init.initialized init.aligned
  obtain ⟨slots,ran,pub⟩ := reflected typed host run initial
  exact ⟨_,(comparable c inputs host).mpr ⟨_,_,Groups.root_source c.chain.image,ran,rfl⟩,slots,rfl,pub⟩

/-- Every prefix avoids an undefined C operation. A host that gives no
    response yields no additional transition at its invocation. -/
theorem defined (c : Certified src tgt root symbol u ds) (init : Initial c store args)
    (host : Supplies (catalog src) h) (path : Prefix u h (Program.start u.definitions symbol store) st last final) :
    last ≠ .undefined := by
  have typed := c.chain.target.checked.typed
  exact prefix_safe typed host path (Groups.initial_frame (m := {}) (policy := {}) c.chain.image typed init.initialized init.aligned)

/-- With a deterministic host implementation, the source and the
    executable C interpreter have the same terminating statuses and
    final host states. The value relation is in the transfer theorems. -/
theorem status_iff (c : Certified src tgt root symbol u ds) (inputs : Inputs c.chain args)
    (init : Initial c store args) (host : Supplies (catalog src) (Vive.C.Scalar.Foreign.responses service)) :
    (∃ values, Original src root policy (Vive.C.Scalar.Foreign.responses service) args m st (some (ok,values)) m final) ↔
      ∃ fuel dest, Vive.C.Scalar.Foreign.run u.definitions service fuel (Program.start u.definitions symbol store,st) =
        (.returned ok dest,final) := by
  constructor
  · rintro ⟨values,ran⟩
    obtain ⟨_,flag,out,program,_,eq,_⟩ := source_to_c c inputs init host ran
    have same : flag = ok := (Prod.mk.inj (Option.some.inj eq)).1
    obtain ⟨fuel,h⟩ := replay_of_run program
    exact ⟨fuel,out,same ▸ h⟩
  · rintro ⟨fuel,dest,ran⟩
    obtain ⟨_,srcRun,slots,rfl,_⟩ := c_to_source c inputs init host (run_of_replay ran) policy m
    exact ⟨_,srcRun⟩

end ViveProofs.Renderer.Hosted
