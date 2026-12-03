-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Creation.Storage
import Vive.Core.Reference.Library.SharedCell.Port

/-! Read both allocation branches of the selected shared_new body.
    The accepted branch uses the same transport reader as lock and
    unlock. The refused branch completes without a provider call. -/
namespace Vive.Core.Reference.Library.SharedCell.Creation

def inputs : Cells := #[atom .item,.vacant,.vacant]
def raw : Cells := #[atom .full,.vacant]
def success : Transfer.End Unit (Adapter.Payload Unit Content) := ⟨#[.vacant,key],true,#[.vacant,share,share],0⟩
def refusal : Transfer.End Unit (Adapter.Payload Unit Content) := ⟨raw,false,inputs,1⟩
def symbol := "vv_shared_new"

def spec : Transfer.Spec Unit (Adapter.Payload Unit Content) where
  symbol := symbol
  inputs := inputs
  request := raw
  retry := false
  after ok := if ok then success else refusal
  initial := 2
  atRequest := 3

def layout : Dialogue.Replies := ⟨#[.vacant,.word],#[.keep 0,.vacant]⟩

def route (element : Ty) : Route := ⟨.create,0,element,1,true⟩

structure Certificate (p : Checked) (q : CheckedProc) where
  ready : Transfer.Body (scope true) p q spec
  denied : Adapter.Completion (scope false) p (Adapter.entry (scope false) q inputs) 2 false inputs 3
  element : Ty
  profile : Dialogue.abi ready.callee.decl = layout
  posted : (Provider.Shared.port? ready.callee.decl).map Route.ofPort = some (route element)

def certify? (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  let ready ← Transfer.inspect? (reader true p) q spec
  let deniedPath ← (reader false p).summarize? q inputs 2
  let denied ← deniedPath.finish? false inputs 3
  let port := Provider.Shared.port? ready.callee.decl
  let selected ← port
  if h : Dialogue.abi ready.callee.decl = layout ∧ port.map Route.ofPort = some (route selected.element) then
    return ⟨ready,denied,selected.element,h.1,h.2⟩
  none

end Vive.Core.Reference.Library.SharedCell.Creation
