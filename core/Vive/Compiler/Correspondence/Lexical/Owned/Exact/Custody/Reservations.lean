-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Custody.Travel

/-!
# Every source reservation counts the assets of its suspended frame

When an opaque invocation faults, there is a held frame for each
pending call of the public prefix. The measure at each identity
is calculated from that invocation's input, the memory at its
request and its outgoing arguments.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Custody

open Core Reference
open Paths (Location Focus Event)
open Interruption (Stack Origin Pending)
open Reference.Ownership (Asset)
open Destruction (Inventory)

variable {g : Checked} {ctx : Session g σ} {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

private theorem one (stop : Interruption.At p ctx a origin stack) (cause : origin.cause = .fault msg) (credit : Funding ctx)
    (pos : Situated ctx entry a ks) : reserves entry (a.expose p) origin [] = stack.map stock := by
  cases stop with
  | text | item | native => cases cause
  | worker fetch prep found local_ _ _ =>
    simpa only [reserves,List.map_cons,List.map_nil] using congrArg (fun s => [s]) (pos.reserve (p := p) credit fetch prep found local_)

theorem counted (proof : Interruption.Explained p ctx a events origin stack) (cause : origin.cause = .fault msg)
    (credit : Funding ctx) (pos : Situated ctx entry a ks) :
    reserves entry (a.expose p) origin events = stack.map stock := by
  induction proof generalizing entry ks with
  | here stop => exact one stop cause credit pos
  | quiet pre _ ih => exact ih cause (pos.advance pre)
  | go moved _ _ ih =>
    cases moved with
    | enter fetch prep found local_ =>
      have rest := ih cause (pos.enter fetch prep found local_)
      have start := pos.reserve (p := p) credit fetch prep found local_
      rw [Interruption.suspended_enter fetch prep]
      simp only [Paths.Event.expose,reserves,Location.expose_mem,Location.expose_host,List.map_append,List.map_cons,List.map_nil,start]
      simpa using rest
    | reply fetch prep response => simpa [Interruption.suspended,reserves] using ih cause (pos.reply fetch prep response)
    | op fetch ran _ => simpa [Interruption.suspended,reserves] using ih cause (pos.op fetch ran)

theorem unwind (credit : Funding ctx) (proof : Interruption.Unwind p ctx (Location.initial ctx) events origin stack msg) :
    reserves (Interruption.Input ctx) (Interruption.Input ctx) origin events = stack.map stock :=
  counted proof.physical proof.caused credit (begin ctx)

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Custody
