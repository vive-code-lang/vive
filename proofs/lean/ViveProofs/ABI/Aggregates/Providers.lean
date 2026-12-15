-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Aggregates
import ViveProofs.ABI.Aggregates.Execution
import ViveProofs.Renderer.Hosted

/-!
# Resource workers and stateful word providers

The certificate first compares the C blocks against the specialized
source graph. A checked optimization can supply the link to an
intermediate graph. A completed provider invocation has the same
status, live values and final host state on both sides. Reference
heap storage is preserved.
-/
namespace ViveProofs.ABI.Aggregates.Providers
open Vive.Core Native Native.MappedC.Bodies Reference
open ScalarC.Hosted (catalog Supplies oracle)
open Vive.Compiler.Rendered.Aggregates (Certificate)
open Vive.Compiler.Optimization (observed Outcome)
open Vive.C.Mapped
open Body (Cells Space)
open Body.Providers (dispatch program)
open Vive.C.Scalar.Foreign (Host responses Trace)
open Renderer.Optimization (Observation)
open Renderer.Hosted (Original)
variable {src low : Checked} {u : Vive.C.TranslationUnit} {name sym : String} {ds : Option (List String)}
variable {policy : RunPolicy} {m : Memory} {cells : Cells} {space : Space} {obs : Observation}
variable {host : Host σ} {st final : σ}

def Inputs (c : Certificate src low name sym u ds) (args : Slots) :=
  FrameOccupancy.Composition.Inputs src.records c.original.decl args

def Represents (c : Certificate src low name sym u ds) (space : Space) (m : Memory) (out : Observation) (ok : Bool) (dest : Cells) :=
  ∃ slots, observed c.image.root.proc.decl.args.length (.returned ok slots) = out ∧ Published c.image m space ok slots dest

theorem comparable (c : Certificate src low name sym u ds) (inputs : Inputs c args) (sup : Supplies (catalog src) host) :
    Original src name policy host args m st obs endMem final ↔
      Outcome c.target name policy (oracle (catalog src) host) args m st obs endMem final := by
  cases c with
  | direct => rfl
  | optimized covered _ chain =>
    exact chain.optimization.outcomes (chain.optimization.requires_of chain.selected inputs (Renderer.Hosted.supplies_values covered sup))

theorem source_to_c (c : Certificate src low name sym u ds) (inputs : Inputs c args)
    (init : Initial c.image space m cells args) (sup : Supplies (catalog src) host)
    (original : Original src name policy host args m st obs endMem final) :
    endMem = m ∧ ∃ ok dest, Linked u space sym cells host st ok dest final ∧ Represents c space m obs ok dest := by
  obtain ⟨_,_,found,ran,seen⟩ := (comparable c inputs sup).mp original
  cases Option.some.inj ((Inventory.contains c.image.selected).1.symm.trans found)
  obtain ⟨ok,s,dest,rfl,eq,run_,live⟩ := realized sup ran (starts init)
  exact ⟨eq,ok,dest,run_,s,seen,live⟩

theorem c_to_source (c : Certificate src low name sym u ds) (inputs : Inputs c args)
    (init : Initial c.image space m cells args) (sup : Supplies (catalog src) host)
    (ran : Linked u space sym cells host st ok dest final) (policy : RunPolicy) :
    ∃ obs, Original src name policy host args m st obs m final ∧ Represents c space m obs ok dest := by
  obtain ⟨slots,source,pub⟩ := reflected sup ran (starts (policy := policy) init)
  have selected := (Inventory.contains c.image.selected).1
  exact ⟨_,(comparable c inputs sup).mpr ⟨_,_,selected,source,rfl⟩,slots,rfl,pub⟩

theorem safe (c : Certificate src low name sym u ds) (init : Initial c.image space m cells args)
    (sup : Supplies (catalog src) host)
    (tr : Trace (dispatch (program u) space) host (Body.start (program u).workers sym cells) st dst final) :
    dst ≠ .undefined := defined sup tr (starts (policy := {}) init)

theorem no_trap (c : Certificate src low name sym u ds) (init : Initial c.image space m cells args)
    (sup : Supplies (catalog src) host)
    (tr : Trace (dispatch (program u) space) host (Body.start (program u).workers sym cells) st dst final) :
    dst ≠ .trapped := (ordinary sup tr (starts (policy := {}) init)).2

/-- The deterministic executable service can be used in place of a
relational host. The number of steps may change under optimization. -/
theorem status_iff (c : Certificate src low name sym u ds) (inputs : Inputs c args)
    (init : Initial c.image space m cells args) (sup : Supplies (catalog src) (responses service)) :
    (∃ values, Original src name policy (responses service) args m st (some (ok,values)) m final) ↔
      ∃ k dest, Body.Providers.invoke u space service sym cells st k = (.returned ok dest,final) := by
  constructor
  · rintro ⟨values,source⟩
    obtain ⟨_,flag,dest,tr,_,seen,_⟩ := source_to_c c inputs init sup source
    have same : flag = ok := congrArg Prod.fst (Option.some.inj seen)
    subst flag
    obtain ⟨k,h⟩ := Renderer.Hosted.drive_of_trace tr
    exact ⟨k,dest,h⟩
  · rintro ⟨k,dest,run_⟩
    have tr : Linked u space sym cells (responses service) st ok dest final := Renderer.Hosted.trace_of_drive run_
    obtain ⟨_,done,_,rfl,_⟩ := c_to_source c inputs init sup tr policy
    exact ⟨_,done⟩

end ViveProofs.ABI.Aggregates.Providers
