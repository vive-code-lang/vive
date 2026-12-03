-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.Loop
import Vive.Compiler.Correspondence.Marked.Body.Carry

/-!
# A recurrent source while statement

A phase starts immediately before evaluating the condition. The lexical
state is captured at that point. A break or a false condition continues
in the surrounding scope. Fallthrough and continue first close the body
scope, then transfer the current bindings to the next phase. An early
return or failure observes the pending obligations at its own site.
-/
namespace Vive.Compiler.Correspondence.Marked.Body

def handoff (shape : State) (ps : List Placement) : Action Unit :=
  ⟨fun s _ =>
    match shape.carry s with
    | .error why => .unsupported why
    | .ok xs =>
      match pin ps xs with
      | none => .unsupported "changed a constant or a carried layout"
      | some bs => .stop (.again bs)⟩

theorem handoff_saved (seen : Evaluates env ((handoff shape ps).run s k) trace (.again bs))
    (fit : Fits env bs slots) : ∃ xs, shape.carry s = .ok xs ∧ Saved env xs ps slots := by
  simp only [handoff] at seen
  split at seen
  · cases seen
  · rename_i xs carried
    split at seen
    · cases seen
    · rename_i vals held
      cases seen
      exact ⟨xs,carried,bs,held,fit⟩

theorem handoff_preserves (seen : Evaluates env ((handoff shape ps).run s k) trace (.again bs))
    (fit : Fits env bs slots) (restore : shape.restore ps = .ok next) (calls : List Exchange) :
    next.ownerRoles = s.ownerRoles ∧ next.ownerValues ⟨slots,calls⟩ = s.ownerValues env := by
  obtain ⟨_,captured,saved⟩ := handoff_saved seen fit
  exact State.ownersPreserved captured restore saved calls

def singlePass (body : Array Surface.Stmt) :=
  match body.toList with
  | [.ret ..] => true
  | [.transfer n] => n.text == "break"
  | _ => false

def stepWhile (check : Action Bool) (body again : Action Unit) : Action Unit := do
  if ← check then
    inScope (inLoop body)
    let motion := (← current).motion
    proceed .ordinary
    if motion != .finish then again

def resumeWhile (check : Action Bool) (body : Action Unit) (shape : State) (k : Unit → State → Script)
    (ps : List Placement) : Script :=
  match shape.restore ps with
  | .error why => .unsupported why
  | .ok restored => (stepWhile check body (handoff shape ps)).run restored k

def loopWhile (ports : Ports) (site : Surface.Site) (written : Std.HashSet String) (check : Action Bool) (body : Action Unit) : Action Unit :=
  ⟨fun s k =>
    if s.repeating then
      (stepWhile check body (missing "nested recurrent loop")).run s k
    else
      match s.carry s with
      | .error why => .unsupported why
      | .ok xs =>
        .stop (.enter site ⟨xs,s.moving written⟩ (fun ps => (resumeWhile check body s k ps).protocol ports 0))⟩

end Vive.Compiler.Correspondence.Marked.Body
