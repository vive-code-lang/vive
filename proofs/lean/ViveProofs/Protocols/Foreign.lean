-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Library

/-! Source-selected foreign callback invocations. The
    concrete reference provider scans the input bytes
    and executes the bound handler on each line. -/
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

end ViveProofs.Protocols.Foreign
