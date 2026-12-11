-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.IR.ExitMasks
import Vive.Core.Optimize.CallSummary

namespace Vive.Core

private def formalWord? : SSA.Word → Option Arg
  | .literal n | .use (.literal n) => some (.lit n)
  | .use (.input i) => some (.reg i)
  | _ => none

private def access? (callee : String → Option ExactAccess) (ins : Operation SSA.Binding SSA.Word) : Option ExactAccess := do
  match ins with
  | .byteLoad dst src i fmt => return ⟨src.home, ← formalWord? i, some fmt, .read dst.home⟩
  | .load dst src i => return ⟨src.home, ← formalWord? i, none, .read dst.home⟩
  | .byteStore dst i value fmt => return ⟨dst.home, ← formalWord? i, some fmt, .write (← formalWord? value)⟩
  | .store dst i value => return ⟨dst.home, ← formalWord? i, none, .write (← formalWord? value)⟩
  | .call name [] args [] =>
    let a ← callee name
    let actual := fun (i : Nat) => (args[i]?).map SSA.Binding.home
    let word : Arg → Option Arg
      | .lit n => some (.lit n)
      | .reg i => do
        let .value _ (some v) .. ← args[i]? | none
        formalWord? (.use v)
    let payload ← match a.payload with
      | .read dst => AccessPayload.read <$> actual dst
      | .write value => AccessPayload.write <$> word value
    return ⟨← actual a.view, ← word a.index, a.layout, payload⟩
  | _ => none

private inductive AccessState where
  | before | committed | refused
  deriving BEq, Inhabited

/-- Copies already share an SSA definition. A join carries the read only when
    every incoming value has that meaning. Resolve demanded block arguments once. -/
private def readResults (p : CheckedProc) (loads : Std.HashSet SSA.Value) (returns : List SSA.Value) : Bool := Id.run do
  if returns.all loads.contains then return true
  let mut known := loads
  let mut active : Std.HashSet SSA.Value := {}
  let mut work := returns.map (·,false)
  while !work.isEmpty do
    let (value,leaving) :: rest := work | break
    work := rest
    if leaving then known := known.insert value; active := active.erase value; continue
    if known.contains value then continue
    let some param := p.graph.parameter? value | return false
    let incoming := param.inputs
    if incoming.isEmpty || active.contains value then return false
    active := active.insert value
    work := incoming.foldl (fun ws v => (v,false) :: ws) ((value,true) :: work)
  return true

/-- Follow both exits of each access and track the value returned by reads. -/
private def traceAccess? (p : CheckedProc) (callee : String → Option ExactAccess)
    (arity view : Nat) (result : Option Nat) : Option ExactAccess := do
  let locals := p.decl.locals.toArray
  let localWord := fun i => i ≥ arity &&
    (locals[i-arity]?).any fun s => s.ty == .word && s.placeHome.isNone
  let mut found : Option ExactAccess := none
  let mut loads : Std.HashSet SSA.Value := {}
  let mut returns := []
  let mut seen : Std.HashMap Nat AccessState := {}
  let mut active : Std.HashSet Nat := {}
  let mut work := [(0, AccessState.before, false)]
  while !work.isEmpty do
    let (pc,state,leaving) :: rest := work | break
    work := rest
    if leaving then active := active.erase pc; continue
    guard (!active.contains pc)
    if let some previous := seen[pc]? then
      guard (state == previous)
      continue
    seen := seen.insert pc state
    active := active.insert pc
    work := (pc,state,true) :: work
    let site ← p.graph.sites[pc]?
    match site.instruction with
    | .jump next => work := (next,state,false) :: work
    | .step op yes no =>
      if let some a := access? callee op then
        guard (state == .before)
        guard (a.view == view)
        let mut action := a
        match a.payload with
        | .read dst =>
          let out ← result
          guard (dst == out || localWord dst)
          loads := loads.insert (.result pc dst true)
          action := {a with payload := .read out}
        | .write _ => guard result.isNone
        guard (found.all (· == action))
        found := some action
        work := (yes,.committed,false) :: (no,.refused,false) :: work
        continue
      match op with
      | .cmp .. => work := (yes,state,false) :: (no,state,false) :: work
      | .set dst _ =>
        guard (localWord dst.home || (some dst.home == result && state == .committed))
        work := (yes,state,false) :: work
      | .clear dst | .drop dst =>
        guard (localWord dst.home)
        work := (yes,state,false) :: work
      | _ => none
    | .ret true =>
      guard (state == .committed)
      if let some out := result then
        let returned ← site.returns.find? (·.home == out)
        returns := returned.value :: returns
    | .ret false => guard (state == .refused)
    | .fault => none
  guard (readResults p loads returns)
  found

/-- All paths must perform the same access exactly once, return its outcome
    and publish its result unchanged. No earlier write can be skipped. -/
def ExactAccess.ofProc? (p : CheckedProc) (callee : String → Option ExactAccess) : Option ExactAccess := do
  guard (p.decl.nativeLeaf.isNone && !p.code.isEmpty)
  let view ← p.decl.args.findIdx? fun s => s.ty.isByteView || s.ty == .owner
  let result := p.decl.args.findIdx? (!·.live)
  -- One live view, at most one vacant result, and otherwise live words.
  guard (Analysis.Indexed.all p.decl.args fun i s =>
    if i == view then s.live else s.ty == .word && (s.live || some i == result))
  let arity := p.decl.args.length
  -- Success publishes every formal. Refusal restores the entry mask.
  guard (p.decl.withExitMasks arity fun kept restored =>
    p.decl.args.all fun s => kept s.name && restored s.name == s.live)
  traceAccess? p callee arity view result

end Vive.Core
