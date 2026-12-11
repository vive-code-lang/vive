-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Query
import Vive.Core.Result

/-! All selected workers see the same launch configuration. Split
    only unresolved decisions. In particular, a denial of one bank
    and epoch rules out denial of every other pair. -/
namespace ViveProofs.Concurrency.Communication.Service
open Vive.Core (Result)
open Vive.Runtime.Service (RunOptions)
open Vive.Compiler.Service

abbrev Applicable (scope : Launch.Domain) (P : RunOptions → Prop) := ∀ c, scope.has c → P c

private def split : Launch.Split (fun scope => Result (PLift (Applicable scope P))) :=
  fun s k unset visit => do
    let yes ← visit true
    let no ← visit false
    return ⟨fun cfg ok => by
      cases answer : k.read cfg
      · exact no.down cfg ((Launch.Domain.choice s unset _).mpr ⟨ok,answer⟩)
      · exact yes.down cfg ((Launch.Domain.choice s unset _).mpr ⟨ok,answer⟩)⟩

def branch (scope : Launch.Domain) (q : Launch.Query)
    (cont : (part : Launch.Domain) →
      Applicable part (fun c => q.read c = q.read part.value) → Result (PLift (Applicable part P))) :
    Result (PLift (Applicable scope P)) :=
  Launch.divide split scope q.tests fun part _ known =>
    cont part fun _ ok => Launch.Query.answer known ok

theorem Applicable.start (valid : Applicable {} P) : ∀ cfg, P cfg :=
  fun cfg => valid cfg (Launch.Domain.initially cfg)

end ViveProofs.Concurrency.Communication.Service
