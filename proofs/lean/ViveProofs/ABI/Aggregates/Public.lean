-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Aggregates.Public.Result

/-!
# Public word calls through private aggregates

A worker group can contain private record objects while its public
signature consists of scalar words. Compare the entire public call
to the retained surface meaning, with one stateful provider on both
sides and the actual range checks before any provider interaction.
-/
namespace ViveProofs.ABI.Aggregates.Public
open Vive.Core Native.ScalarC.Hosted Native.MappedC.Bodies
open Vive.C.Scalar.Foreign (Service responses)
open Vive.Compiler.ValueABI (words)
open Vive.Compiler.Rendered.Authority (Preview)
open Vive.Compiler.Rendered.Aggregates (Certificate)
open Vive.Compiler.Rendered.Aggregates.Public (Call)
variable {svc : Service σ} {xs : List UInt64}

private theorem original (c : Certificate src low name sym u ds) : src.findProc? name = some c.original := by
  cases c with
  | direct im => exact (Inventory.contains im.selected).1
  | optimized _ _ chain => exact chain.selected

theorem status_iff (c : Call src low root n 0 false action) (size : xs.length = n)
    (host : Supplies (catalog src) (responses svc)) :
    Tuple.Services.Returns (run c svc xs dst caller st) ok fields store last ↔
      Tuple.Services.Status src root n policy svc (words xs) m st ok last ∧ fields = none ∧ store = caller :=
  Tuple.Services.flag_iff
    (correspondence c size host (StatusOnly.objects c.public_.shape.outputs) (StatusOnly.ranges c.public_.shape.outputs))

variable (s : Surface.Selected input text registry root) (size : xs.length = n)
  (host : Supplies (catalog s.graph) (responses svc))
include size host

theorem source (c : Call s.graph low root n k style action) (objects : Tuple.Objects (adapter c) dst caller)
    (ranges : Tuple.DestinationsOK (adapter c) dst) :
    Tuple.Services.Correspondence s n k style policy svc (words xs) m st dst caller (run c svc xs dst caller st) := by
  rw [Tuple.Services.Correspondence,Tuple.Services.retained s (original c.worker) c.original.1]
  exact correspondence c size host objects ranges

theorem permitted (v : Preview req input s.graph root) (given : v.names ⊆ permits)
    (c : Call s.graph low root n k style (.ok v.product)) (objects : Tuple.Objects (adapter c) dst caller)
    (ranges : Tuple.DestinationsOK (adapter c) dst) :
    (req.withGrants permits).emit input root = .ok c.product ∧
      Tuple.Services.Correspondence s n k style policy svc (words xs) m st dst caller (run c svc xs dst caller st) :=
  ⟨(Exports.Authority.includes v s.reachableNamed given).trans c.emitted,source s size host c objects ranges⟩

end ViveProofs.ABI.Aggregates.Public
