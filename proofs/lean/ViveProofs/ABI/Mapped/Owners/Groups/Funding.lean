-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Lifetime

/-! An issued occupancy certificate funds every active frame of the
selected ordinary execution, including a suspended nested call. -/
namespace ViveProofs.ABI.Mapped.Owners.Groups

open Vive.Core Reference Reference.Machine
open Reference.FrameOccupancy.Composition (Certificate Inputs)
open Reference.Ownership (Asset)

inductive Funded (p : Checked) (policy : RunPolicy) : Next → Prop where
  | prefix_ {decls : Program} {name : String} {hosted : Bool}
      (cert : Certificate decls p name hosted) (selected : p.findProc? name = some root)
      (inputs : Inputs p.records root.decl args) (start : Asset.capacity.frame args ≤ m.held)
      (visited : Provider.Prefix p policy Provider.closed root args m () f stack mem ()) :
      Funded p policy (.next f stack mem)
  | done : Funded p policy (.stop out mem)

theorem Funded.current (h : Funded p policy (.next f stack mem)) : Asset.capacity.frame f.slots ≤ mem.held := by
  cases h with
  | prefix_ cert selected inputs start visited =>
    have paid := (cert.lifetime selected inputs start .closed Ownership.durable_closed visited).1.funded start
    unfold Ownership.assets at paid
    omega

theorem Funded.advance (h : Funded p policy (.next f stack mem)) (ran : Machine.advance p policy f stack mem = .ok n) :
    Funded p policy n := by
  cases n with
  | stop => exact .done
  | next =>
    cases h with
    | prefix_ cert selected inputs start visited =>
      exact .prefix_ cert selected inputs start (.next visited (.ordinary ran))

end ViveProofs.ABI.Mapped.Owners.Groups
