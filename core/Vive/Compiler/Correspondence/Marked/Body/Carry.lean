-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.State

/-!
# Lexical values at a loop head

A handoff starts with the current values of all pending owners, from
newest to oldest. The remainder holds each lexical value and grant,
including names hidden by shadowing. A backedge preserves the identity,
type and policy of each pending duty. A fresh phase resets the tape
and reconstructs the state from the proposed placements. Reading that
state must produce exactly the new inputs, in the same order.
-/
namespace Vive.Compiler.Correspondence.Marked.Body
open Core

def State.ownerRoles (s : State) : List (Key × Surface.Ty × Option Bool) :=
  s.pending.map fun (key,o) => (key,o.ty,o.policy.map (· == Surface.Ownership.FailurePolicy.replace))

private def content (s : State) : Datum → Datum → Result (List Atom)
  | .atom _, .atom a => pure [a]
  | .packed ty xs, .packed t vs => if ty = t ∧ xs.length = vs.length then pure vs else throw "changed layout"
  | .result b v, .result t w => if b = t then content s v w else throw "changed case"
  | .owner k, .owner j => if k = j then pure [] else throw "changed owner identity"
  | .grant k, .grant j => do
    unless k == j do throw "changed grant identity"
    let some grant := s.grants[j]? | throw "missing grant"
    return [grant.value]
  | _, _ => throw "unsupported carried value"

def State.moving (s : State) (written : Std.HashSet String) :=
  List.replicate s.pending.length true ++ s.names.flatMap fun (name,key) =>
    let v := s.vars[key]!
    let slots := ((content s v v).toOption.getD []).length
    List.replicate slots (written.contains name || (v matches .grant _))

private def bindings (shape s : State) : Result (List Atom) := do
  let items ← shape.names.mapM fun (name,key) => do
    let some prior := shape.vars[key]? | throw s!"missing original '{name}'"
    let some v := s.vars[key]? | throw s!"missing carried '{name}'"
    content s prior v
  return items.flatten

def State.carry (shape s : State) : Result (List Atom) :=
  if !s.residents.isEmpty then .error "loan across a recurrent loop head"
  else if shape.ownerRoles = s.ownerRoles ∧ shape.names = s.names then do
    let rest ← bindings shape s
    return s.pending.map (·.2.owner) ++ rest
  else .error "changed live bindings"

/-- The new phase receives exactly the current owner values, ordered
by the original identity and cleanup role. -/
theorem State.carried (captured : State.carry before s = .ok xs) :
    before.ownerRoles = s.ownerRoles ∧ before.names = s.names ∧
      ∃ rest, xs = s.pending.map (·.2.owner) ++ rest := by
  unfold carry at captured
  split at captured <;> try contradiction
  split at captured <;> try contradiction
  rename_i valid
  obtain ⟨r,_,done⟩ := Result.bind_ok captured
  exact ⟨valid.1,valid.2,r,Except.ok.inj done.symm⟩

private abbrev Restore := StateT (List Atom) Result

private def draw : Restore Atom := do
  let a :: tail ← get | throw "missing carried value"
  set tail
  return a

private def value (s : State) : Datum → Restore (Datum × State)
  | .atom _ => do return (.atom (← draw),s)
  | .packed ty vs => do return (.packed ty (← vs.mapM fun _ => draw),s)
  | .result b v => do
    let (w,s) ← value s v
    return (.result b w,s)
  | .owner k => pure (.owner k,s)
  | .grant k => do
    let some held := s.grants[k]? | throw "missing grant"
    let next ← draw
    return (.grant k,{s with grants := s.grants.insert k {held with value := next}})
  | _ => throw "unsupported carried value"

private def recover (s : State) : Restore State := do
  let pending ← s.pending.mapM fun (key,o) => do
    let v ← draw
    return (key,{o with owner := v})
  let mut state := {s with index := 0, vars := {}, pending}
  for (_,key) in s.names do
    let some old := s.vars[key]? | throw "missing original declaration"
    let (w,t) ← value state old
    state := {t with vars := t.vars.insert key w}
  return state

def State.restore (s : State) (ps : List Placement) : Result State := do
  let xs := ps.map Placement.atom
  let (next,_) ← (recover s).run xs
  if (s.carry next).toOption = some xs then pure next else throw "incomplete lexical state"

theorem State.restored (transfer : State.restore before ps = .ok next) :
    before.carry next = .ok (ps.map Placement.atom) := by
  obtain ⟨⟨s,_⟩,_,rest⟩ := Result.bind_ok transfer
  dsimp only at rest
  split at rest <;> try contradiction
  rename_i checked
  cases rest
  cases eq : before.carry next <;> simp_all [Except.toOption]

/-- A restored phase keeps all lexical values of the preceding one. -/
theorem State.preserved (transfer : State.restore before ps = .ok next)
    (saved : Saved env xs ps slots) (calls : List Exchange) :
    ∃ values, before.carry next = .ok values ∧
      values.map (·.value ⟨slots,calls⟩) = xs.map (·.value env) :=
  ⟨_,restored transfer,by simpa [Function.comp_def] using saved.recovered calls⟩

def State.ownerValues (s : State) (env : Tape) := s.pending.map (·.2.owner.value env)

/-- The carried prefix consists exactly of the live owners. Their
current values and declared roles transfer together through the
frame, including owners edited in the preceding round. -/
theorem State.ownersPreserved (before : State.carry shape s = .ok xs)
    (after_ : shape.restore ps = .ok next) (saved : Saved env xs ps slots) (calls : List Exchange) :
    next.ownerRoles = s.ownerRoles ∧ next.ownerValues ⟨slots,calls⟩ = s.ownerValues env := by
  obtain ⟨ys,read,equal⟩ := State.preserved after_ saved calls
  obtain ⟨oldRoles,_,rest,old⟩ := State.carried before
  obtain ⟨newRoles,_,more,new⟩ := State.carried read
  have same := newRoles.symm.trans oldRoles
  have len : next.pending.length = s.pending.length := by simpa [ownerRoles] using congrArg List.length same
  refine ⟨same,?_⟩
  rw [old,new] at equal
  simp only [List.map_append,List.map_map,Function.comp_def] at equal
  exact List.append_inj_left equal (by simpa [ownerValues] using len)

end Vive.Compiler.Correspondence.Marked.Body
