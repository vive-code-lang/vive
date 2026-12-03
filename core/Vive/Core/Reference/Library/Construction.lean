-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Visible

/-! The construction library's contract parameterized by the
    selected publisher and disposer. The publisher may return a
    changed draft on refusal. The disposer receives precisely that
    draft and consumes it on both outcomes. -/
namespace Vive.Core.Reference.Library.Construction

open Dialogue

structure Bindings where
  publisher : Target
  disposer : Target
  deriving DecidableEq, Repr

def publish : Replies := ⟨#[.vacant,.value],#[.value,.vacant]⟩
def discard : Replies := ⟨#[.vacant],#[.vacant]⟩

def Bindings.ports (b : Bindings) : Ports := fun target =>
  if target = b.publisher then some publish else if target = b.disposer then some discard else none

def inputs : Cells := #[itemAt 0 0,.vacant]

def Bindings.script (b : Bindings) : Script :=
  let sent := Script.done true #[.vacant,itemAt 0 1]
  let refused := Script.done false #[.vacant,.vacant]
  let clean := Script.call b.disposer #[itemAt 0 0] discard refused refused
  .call b.publisher inputs publish sent clean

def checked (p : Checked) (q : CheckedProc) (b : Bindings) : Bool :=
  decide (dialogue? b.ports p q inputs = some b.script)

theorem implements {b : Bindings} (ok : checked p q b) : Implements p q inputs b.script :=
  dialogue_sound (of_decide_eq_true ok)

private def binding? (p : Checked) : Instr → Option Target
  | .step (.call name ..) .. => (p.findProc? name).map (Dialogue.target name)
  | _ => none

/-- Recover the concrete methods from the monomorphized library body,
    and verify the entire dialogue with those targets. -/
def bindings? (p : Checked) (q : CheckedProc) : Option {b : Bindings // checked p q b} := do
  let [publisher,disposer] := q.code.toList.filterMap (binding? p) | none
  let b := {publisher,disposer}
  if h : checked p q b then some ⟨b,h⟩ else none

end Vive.Core.Reference.Library.Construction
