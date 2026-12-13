-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Fold
import Vive.Core.IR.ExitMasks
import Vive.Core.CLayout.Types
import Vive.Core.CallEffects.Sources
import Vive.Core.KeyLower

/-! Select owning roots and check how each formal crosses the host boundary. -/
namespace Vive.Core.Native.HostOwning

structure Owner where
  name : String
  ty : Ty
  rustType : Option String

def Owner.isHost (o : Owner) : Bool := o.rustType.isSome

structure Method where
  owner : String
  name : String
  proc : String
  sourceName : String
  receiver : String

private structure Owners where
  ordered : Array Owner := #[]
  byName : Std.HashMap String Owner := {}
  byType : Std.HashMap Ty Owner := {}

/-- A store can hold another owner of the same type. Check each reachable
    type once, even across siblings or a cycle of store descriptors. -/
private def movable (p : Checked) (ty : Ty) : Result Unit := do
  discard <| Analysis.Reachable.extendFromRoots [ty] children {}
where
  children : Ty → Result (List Ty)
    | .word | .owner => return []
    | .cell t | .buf t | .slots t => return [t]
    | t@(.named ..) => do
      if (t.scopedRoots? p.records).isSome then
        throw s!"{t.spelling}: scoped owner requires a live shared view and cannot be exported"
      if (t.hostOwnedBinding p.records).isSome then return []
      let some params := t.dropParams p.records
        | throw s!"{t.spelling}: no implicit disposer; first owning profile requires closed structural disposal"
      unless params.isEmpty do
        throw s!"{t.spelling}: first profile requires a closed structural disposer"
      return (← concreteFields p t).map (·.ty)
    | t => throw s!"{t.spelling}: first profile rejects borrowed, address-dependent, cursor and unresolved storage"

private def ownerFor (p : Checked) (owners : Owners) (ty : Ty) : Result Owner := do
  let target := match ty with | .ref t => t | _ => ty
  let some owner := owners.byType[target]? | do
    -- Declared owners passed movable during configuration. Diagnose unsupported
    -- storage before asking for a declaration that could never admit it.
    unless ty.isBorrowed do movable p ty
    throw s!"{target.spelling}: exported ownership type needs one API type declaration"
  return owner

private def parseConfig (p : Checked) (src : String) (entry : String → Result String) : Result (Owners × List Method) :=
  go (src.splitOn "\n") {} #[] {}
where
  go : List String → Owners → Array Method → Std.HashSet (String × String) → Result (Owners × List Method)
    | [], owners, methods, _ => do
      unless !owners.ordered.isEmpty && !methods.isEmpty do throw "expected API types and methods"
      return (owners, methods.toList)
    | line :: rest, owners, methods, keys => do
      let words := (((line.splitOn "#").head!).split Char.isWhitespace).filter (· != "")
      match words with
      | [] => go rest owners methods keys
      | ["type", name, proc, slot] =>
        unless Identifier.valid name do throw "API type must be an ASCII identifier"
        let d := (← p.procedure (← entry proc)).decl
        let some s := d.args.find? (·.name == slot)
          | throw s!"{d.name}: no formal '{slot}'"
        unless s.ty.owns do throw s!"{name}: API type must own its representation"
        movable p s.ty
        let item : Owner := ⟨name,s.ty,(s.ty.hostOwnedBinding p.records).map (·.typeIdentity)⟩
        let ⟨ordered,byName,byType⟩ := owners
        let (named, byName) := byName.containsThenInsert name item
        let (typed, byType) := byType.containsThenInsert s.ty item
        if named || typed then throw "duplicate API owner"
        go rest ⟨ordered.push item,byName,byType⟩ methods keys
      | ["method", owner, name, proc, receiver] =>
        unless Identifier.valid name && name != "as_ref" do throw "invalid or reserved API method name"
        let (seen, next) := keys.containsThenInsert (owner,name)
        if seen then throw "duplicate API method"
        go rest owners (methods.push ⟨owner,name,← entry proc,proc,receiver⟩) next
      | _ => throw "expected: type API_NAME PROCEDURE SLOT | method API_NAME METHOD PROCEDURE RECEIVER_OR_-"

inductive ReceiverMode where
  | shared | edit | move
  deriving BEq

def ReceiverMode.spelling : ReceiverMode → String
  | .shared => "shared" | .edit => "mut" | .move => "move"

/-- One ABI plan determines both entry heads and the Rust caller construction. -/
inductive ABICaller where
  | wordInput | hostInput | controlInput | sharedHost | sharedControl | sharedBytes
  | wordOutput | hostOutput | controlOutput | loanOutput
  | receiver (mode : ReceiverMode)
  deriving BEq

def ABICaller.spelling : ABICaller → String
  | .wordInput => "word_input" | .hostInput => "host_input" | .controlInput => "control_input"
  | .sharedHost => "shared_host" | .sharedControl => "shared_control" | .sharedBytes => "shared_bytes"
  | .wordOutput => "word_output" | .hostOutput => "host_output"
  | .controlOutput => "control_output" | .loanOutput => "loan_output"
  | .receiver mode => mode.spelling ++ "_receiver"

structure ABISlot where
  slot : Slot
  index : Nat
  apiType : String
  caller : ABICaller
  ok : Bool
  err : Bool

/-- One checked procedure can back methods with different receivers. -/
structure Signature where
  program : Checked
  args : List ABISlot

structure Root extends Signature where
  method : Method
  receiver : Option (Nat × ReceiverMode)

private def admitSlot (p : Checked) (owners : Owners) (name : String)
    (s : Slot) (i : Nat) (ok err : Bool) : Result ABISlot := do
  let (apiType, caller) ← match s.ty with
    | .word => pure ("u64", if s.live then ABICaller.wordInput else .wordOutput)
    | .bytes => do
      unless s.live && ok && err && s.origins.isNone do
        throw s!"{name}.{s.name}: borrowed bytes must be incoming and remain live on both exits"
      pure ("bytes", .sharedBytes)
    | .ref _ => do
      let o ← ownerFor p owners s.ty
      if s.live then
        unless ok && err && s.origins.isNone do
          throw s!"{name}.{s.name}: incoming reference must remain live"
        pure (o.name, if o.isHost then .sharedHost else .sharedControl)
      else
        unless o.isHost && s.origins.isSome do
          throw s!"{name}.{s.name}: returned loan must refer to a nominal host value"
        pure (o.name, .loanOutput)
    | t => do
      if t.isBorrowed then throw "owning profile supports only read-only owner references and incoming bytes"
      let o ← ownerFor p owners t
      pure (o.name, if o.isHost then (if s.live then .hostInput else .hostOutput)
        else if s.live then .controlInput else .controlOutput)
  return ⟨s, i, apiType, caller, ok, err⟩

private def signature (owners : Owners) (reader : RootReader) (proc : String) : Result Signature := do
  let (lowered, named) ← reader.select proc
  let faulty ← lowered.faultingProcs
  if faulty.contains proc then
    throw s!"{proc}: reachable post-lowering Fault path (including callees); owning export refused"
  for f in lowered.procs do
    if f.decl.nativeLeaf.isSome then
      let leaf := ((InstanceNames.originals named).get f.decl.name).spelling
      throw s!"{proc}: reachable foreign leaf '{leaf}' is outside first owning profile"
  let d := (← lowered.procedure proc).decl
  unless !d.isPrivate && d.params.isEmpty do throw "owning entry must be public and concrete"
  let args ← d.withExitMasks d.args.length fun ok err =>
    d.args.mapIdxM fun i s => admitSlot lowered owners d.name s i (ok s.name) (err s.name)
  -- Selection resolved every call. Unbound source methods outside the closure
  -- must not count as faulty workers when preparing the owning unit.
  return ⟨{lowered with methods := []},args⟩

private def Signature.bind (sig : Signature) (owner : Owner) (method : Method) : Result Root := do
  let args := sig.args
  let receiver ← if method.receiver == "-" then pure none else do
    let some arg := args.find? (·.slot.name == method.receiver)
      | throw s!"{method.proc}: no formal '{method.receiver}'"
    unless arg.slot.live do throw "receiver must be live on entry"
    if arg.slot.ty == .ref owner.ty then pure (some (arg.index, ReceiverMode.shared)) else do
      unless arg.slot.ty == owner.ty do throw "receiver type differs from API owner"
      pure (some (arg.index, if arg.ok && arg.err then .edit else .move))
  for arg in args do
    if arg.caller == .loanOutput then
      let some (_, mode) := receiver | throw "returned loan requires a shared receiver"
      unless mode == .shared && arg.slot.exactRoot? == some method.receiver do
        throw "returned loan must derive from the shared receiver"
  return ⟨sig,method,receiver⟩

/-- Resolve owners first, then check methods in declaration order. Aliases
    share key lowering and slot checks but select their receivers separately. -/
def select (p : Checked) (config : String) (entry : String → Result String) : Result (List Owner × List Root) := do
  let (owners, methods) ← parseConfig p config entry
  let reader : RootReader := if methods.length > 1 then p.rootReader else ⟨p.reachableNamed⟩
  return (owners.ordered.toList, ← resolve owners reader methods {} #[])
where
  resolve (owners : Owners) (reader : RootReader) : List Method → Std.HashMap String Signature → Array Root → Result (List Root)
    | [], _, roots => pure roots.toList
    | method :: rest, known, roots => do
      let some owner := owners.byName[method.owner]? | throw "unknown API owner"
      if owner.isHost then throw "methods belong to generated native owners; Rust T remains its original type"
      let (sig,known) ← match known[method.proc]? with
        | some sig => pure (sig,known)
        | none => do
          let sig ← signature owners reader method.proc
          pure (sig,known.insert method.proc sig)
      let root ← sig.bind owner method
      resolve owners reader rest known (roots.push root)

end Vive.Core.Native.HostOwning
