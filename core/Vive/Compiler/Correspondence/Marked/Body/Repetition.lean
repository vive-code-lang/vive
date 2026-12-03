-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.Loop
import Vive.Compiler.Correspondence.Marked.Body.Carry
import Vive.Compiler.Correspondence.Marked.Markers

/-!
# A recurrent source while statement

A phase starts immediately before evaluating the condition. The lexical
state is captured at that point. A break or a false condition continues
in the surrounding scope. Fallthrough and continue first close the body
scope, then transfer the current bindings to the next phase. An early
return or failure observes the pending obligations at its own site.
-/
namespace Vive.Compiler.Correspondence.Marked.Body

def handoff (shape : State) (ps : List Placement) (lead : List Atom := []) : Action Unit :=
  ⟨fun s _ =>
    match shape.carry s with
    | .error why => .unsupported why
    | .ok xs =>
      match pin ps (lead ++ xs) with
      | none => .unsupported "changed a constant or a carried layout"
      | some bs => .stop (.again bs)⟩

theorem handoff_saved (seen : Evaluates env ((handoff shape ps lead).run s k) trace (.again bs))
    (fit : Fits env bs slots) : ∃ xs, shape.carry s = .ok xs ∧ Saved env (lead ++ xs) ps slots := by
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
  !mayContinue body && match body.back? with
    | some (.ret ..) => true
    | some (.transfer n) => n.text == "break"
    | _ => false

def stepWhile (check : Action Bool) (body again : Action Unit) : Action Unit := do
  if ← check then
    inScope (inLoop body)
    let motion := (← current).motion
    proceed .ordinary
    if motion != .finish then again

/-- For a loop inside a recurrent visit, propose a finite number of
iterations from the tested domain. A true condition at the proposed
bound rejects that path. The validator checks the condition each time. -/
def whileBound (c : Expression.Source) (cond : Surface.Expr) : Nat := Id.run do
  let .binary op _ rhs := cond | return 1
  if op.text != "<" then return 1
  let some info := c.fn.exprs[rhs.site.key]? | return 1
  let .ok bounds := domain c.types info.type | return 1
  if bounds.signed then return 1
  return bounds.upper.toNat

def finiteWhile (check : Action Bool) (body : Action Unit) : Nat → Action Unit
  | 0 => do
    if ← check then missing "nested loop exceeds the proposed bound"
  | n+1 => stepWhile check body ⟨fun s k => (finiteWhile check body n).run s k⟩

def resumeWhile (check : Action Bool) (body : Action Unit) (shape : State) (k : Unit → State → Script)
    (ps : List Placement) : Script :=
  match shape.restore ps with
  | .error why => .unsupported why
  | .ok restored => (stepWhile check body (handoff shape ps)).run restored k

def loopWhile (ports : Ports) (site : Surface.Site) (written : Std.HashSet String)
    (limit : Nat) (check : Action Bool) (body : Action Unit) : Action Unit :=
  ⟨fun s k =>
    if s.repeating then
      (finiteWhile check body limit).run s k
    else
      match s.carry s with
      | .error why => .unsupported why
      | .ok xs =>
        .stop (.enter site ⟨xs,s.moving written⟩ (fun ps => s.interpret ports 0 (resumeWhile check body s k ps)))⟩

/-- The counted backedge preserves the endpoint and every owner while
advancing the implicit source index by exactly one in natural numbers. -/
theorem count_preserves {idx bound : Placement}
    (seen : Evaluates env ((handoff shape (idx :: bound :: ps) [Cursor.advance idx.atom,bound.atom]).run s k)
      trace (.again bs)) (fit : Fits env bs slots) (restore : shape.restore ps = .ok next) (calls : List Exchange)
    (i_ : idx.atom.value env = some (.word i)) (n_ : bound.atom.value env = some (.word n)) (inRange : i < n) :
    next.ownerRoles = s.ownerRoles ∧ next.ownerValues ⟨slots,calls⟩ = s.ownerValues env ∧
      bound.atom.value ⟨slots,calls⟩ = some (.word n) ∧
      ∃ j, idx.atom.value ⟨slots,calls⟩ = some (.word j) ∧ j.toNat = i.toNat+1 := by
  obtain ⟨xs,captured,saved⟩ := handoff_saved seen fit
  change Saved env (_ :: _ :: xs) _ _ at saved
  obtain ⟨ids,owners⟩ := State.ownersPreserved captured restore saved.tail.tail calls
  have values := saved.recovered calls
  obtain ⟨advance,exact_⟩ := Cursor.advance_exact i_ inRange
  simp only [List.map_cons,List.cons.injEq,advance,n_] at values
  exact ⟨ids,owners,values.2.1,_,values.1,exact_⟩

/-- A counted loop with lexical bindings can use the same recurrent
protocol as a while loop. Its two leading inputs hold the implicit
index and the once-evaluated endpoint. -/
def resumeCount (name : Surface.Token) (body : Action Unit) (shape : State) (k : Unit → State → Script)
    (ps : List Placement) : Script :=
  match ps with
  | index :: bound :: rest =>
    match shape.restore rest with
    | .error why => .unsupported why
    | .ok restored =>
      let visit := do
        bindName name (.atom index.atom)
        body
      let advance := handoff shape ps [Cursor.advance index.atom,bound.atom]
      (stepWhile (test ⟨.lt,index.atom,bound.atom⟩) visit advance).run restored k
  | _ => .unsupported "missing count cursor"

def loopCount (ports : Ports) (name : Surface.Token) (bound : Atom) (written : Std.HashSet String)
    (body direct : Action Unit) : Action Unit :=
  ⟨fun s k =>
    if s.counts == .expanded || s.repeating then direct.run s k
    else
      match s.carry s with
      | .error _ => direct.run s k
      | .ok values =>
        let xs := [Atom.literal 0,bound] ++ values
        let inputs := SavedInputs.mk xs ([true,false] ++ s.moving written)
        let round := fun ps => s.interpret ports 0 (resumeCount name body s k ps)
        .stop (.enter name.toSite inputs round)⟩

end Vive.Compiler.Correspondence.Marked.Body
