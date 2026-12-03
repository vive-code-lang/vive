-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Operation.Roles

/-! Select incoming roles from the authored header and nested calls.
Extra selectors contribute anchored inputs. Only the explicitly named
first operation is invoked at entry. An omitted incoming role requires
a unique live match with the declared type and anchor. -/
namespace Vive.Compiler.Correspondence.Operation
open Core
open Surface.Operations (Role Signature)
open Surface (Token)

def State.candidates (s : State) (ty : Shape) :=
  s.names.filter (fun n => (s.read n).any (fun cell => cell.live && cell.shape == ty))

def State.infer (s : State) (ty : Shape) : Result String :=
  match s.candidates ty with
  | [n] => .ok n
  | _ => .error s!"requires exactly one live '{ty.ty}'"

theorem State.unique (found : State.infer s ty = .ok n) :
    s.candidates ty = [n] := by
  unfold infer at found
  split at found <;> first | cases found; assumption | contradiction

private def input (c : Client) (f : Surface.Operations.Input) : Result (String × Shape) := do
  let sig ← c.lookup f.operation
  let some role := sig.roles.find? (·.name == f.formal) | throw s!"unknown input '{f.formal}'"
  unless role.entry && role.anchor == some sig.root && f.anchor.text == c.frame.root do
    throw s!"incorrect input anchor for '{f.name.text}'"
  return (f.name.text,shape c.frame.root role)

def incoming (sig : Signature) := sig.roles.toList.filter (·.entry)

def literals (c : Client) := c.authored.literals.toList.map fun (n,v) => (n.text,v)

def start (c : Client) (sig : Signature) : Result State := do
  unless c.frame.root == sig.root && c.frame.target == sig.target do throw "incorrect outer root or target"
  let extra ← c.authored.extra.toList.mapM (input c)
  unless decide ((named sig ++ extra.map Prod.fst).Nodup) do throw "extra role shadows an initial role"
  let retained := (incoming sig).filter (·.coreType != "word")
  let called := (retained.map fun r => (r.name,shape sig.root r)) ++ extra
  let public_ := (incoming c.frame).map fun r => (r.name,shape sig.root r)
  unless called == public_ do throw "incoming roles differ from the authored header"
  if c.authored.form == .literal then
    let visible := sig.roles.toList.filter (fun r => r.coreType != "word" && (r.entry || r.ok || r.err))
    unless (visible.map (·.name)) == named c.frame do throw "forwarded role order differs"
  let args := literals c
  let hidden := args.map Prod.fst
  let words := sig.roles.toList.filter (·.coreType == "word")
  unless decide hidden.Nodup && hidden.length == words.length do throw "incorrect hidden literal count"
  let mut state := State.start c.frame
  for role in words do
    let some literal := args.lookup role.name | throw s!"missing word '{role.name}'"
    unless role.entry && role.ok && role.err && (state.read role.name).isNone do
      throw s!"cannot hide word '{role.name}'"
    state := state.set role.name (.word (.literal literal))
  return state

def first (c : Client) (p : Checked) : Result (Dispatch c p) := do
  let target := c.authored.target.text
  let callee ← select c p target
  let state ← start c callee.sig
  dispatch target callee state (named callee.sig)

def Dispatch.initialReply (d : Dispatch c p) (ok : Bool) :=
  (literals c).foldl (fun s (n,_) => s.erase n) (d.after 0 ok)

def actual (s : State) (root : String) (sig : Signature) (role : Role) (given : Option String) : Result String :=
  if role.name == sig.root then
    if given.all (· == root) then .ok root else .error "different retained root"
  else if let some name := given then .ok name
  else if !role.entry then .ok role.name
  else if role.coreType == "word" then .error "word inputs must be explicit"
  else s.infer (shape root role)

def nested (c : Client) (p : Checked) (s : State) (t : Token) (args : Array (Token × Token)) :
    Result (Dispatch c p) := do
  let callee ← select c p t.text
  let given := args.toList.map fun (n,v) => (n.text,v.text)
  unless decide (given.map Prod.fst).Nodup && given.all (fun a => (named callee.sig).contains a.1) do
    throw "duplicate or unknown binding"
  let names ← callee.sig.roles.toList.mapM fun r => actual s c.frame.root callee.sig r (given.lookup r.name)
  dispatch t.text callee s names

end Vive.Compiler.Correspondence.Operation
