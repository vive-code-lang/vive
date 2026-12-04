-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Library

/-! Source-selected foreign callback invocations. The
    reference providers execute the bound handlers on
    supplied byte ranges, objects and word slices. -/
namespace ViveProofs.Protocols.Foreign

open Vive.Core Reference
open Vive.Core.Reference.Library.VisitLines
open ViveProofs.Protocols.Library (Body LineScore LineCancel)
open Vive.Core.Reference.Library.Transfer (Replays)

theorem score (b : Body files root name LineScore) (limit : UInt64) (data : ByteView) (m : Memory)
    (policy : RunPolicy) (log : List Turn) :
    let expected := Score.result b.protocol.config limit (views m data)
    Replays (b.protocol.binding.driver policy b.protocol.callback.bound) b.program policy b.proc
      (Score.operands data limit) m log expected.isSome (Score.resultSlots data limit expected)
      (log ++ (Score.initial b.protocol.config limit m data).turns) :=
  b.protocol.replay (Nat.le_refl _)

theorem cancel (b : Body files root name LineCancel) (data : ByteView) (m : Memory) (policy : RunPolicy) (log : List Turn) :
    Cancel.ResultOf b.protocol policy 2 data m log :=
  b.protocol.replay (n := 0) data m log

namespace Borrowed
open Vive.Core.Reference.Library.BorrowedCallback

theorem transcript (b : Body files root name (ViveProofs.Protocols.Library.Borrowed k))
    (script : Script k) (bias : UInt64) (m : Memory) (policy : RunPolicy)
    (log : List (Vive.Core.Reference.Library.BorrowedCallback.Turn k)) :
    let report := script.journal bias
    Replays (b.protocol.binding.driver script policy b.protocol.binding.handler.bound) b.program policy b.proc
      (slots (arguments k bias)) m log report.result.isSome (slots (arguments k bias) report.result)
      (log ++ report.turns) :=
  b.protocol.replay (Nat.le_refl _) script bias m log

theorem weighted (b : Body files root name (ViveProofs.Protocols.Library.Borrowed .weigh))
    (packet : Weights) (bias : UInt64) (m : Memory) (policy : RunPolicy)
    (log : List (Vive.Core.Reference.Library.BorrowedCallback.Turn .weigh)) :
    let result := packet.data[0]?.map fun w => bias + packet.key*w
    Replays (b.protocol.binding.driver (once packet) policy b.protocol.binding.handler.bound) b.program policy b.proc
      (slots (.word bias)) m log result.isSome (slots (.word bias) result) (log ++ [⟨packet,none,result⟩]) :=
  b.protocol.once (Nat.le_refl _) packet bias m log

theorem readCell (b : Body files root name (ViveProofs.Protocols.Library.Borrowed .read))
    (item : Value) (bias : UInt64) (m : Memory) (policy : RunPolicy)
    (log : List (Vive.Core.Reference.Library.BorrowedCallback.Turn .read)) :
    Replays (b.protocol.binding.driver (once item) policy b.protocol.binding.handler.bound) b.program policy b.proc
      (slots (receiver bias)) m log true (slots (receiver bias) (some bias)) (log ++ [⟨item,none,some bias⟩]) :=
  b.protocol.once (Nat.le_refl _) item bias m log

end Borrowed
end ViveProofs.Protocols.Foreign
