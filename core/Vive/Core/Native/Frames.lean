-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.BankEffects
import Vive.Core.Parallel.Site
import Vive.Core.Optimize.CallIndex
import Vive.Core.Optimize.Program

namespace Vive.Core.Native

inductive Tail where
  | restart | sameABI | direct
  deriving BEq, Inhabited

/-- Data slots use the types in the checked IR. A worker also takes bank
    addresses when it or a callee can observe allocation identity or saved words. -/
structure Frames where
  reportBanks : Bool := false
  arms : Std.HashSet String := {}
  banks : Std.HashSet String := {}
  runtime : Bool := false
  channel : Bool := false
  interacting : Std.HashSet String := {}
  silent : Std.HashMap String Bool := {}
  saved : Std.HashMap String (List Nat) := {}
  privateBanks : Std.HashMap String Nat := {}
  tails : Std.HashMap (String × Nat) Tail := {}
  deriving Inhabited

def Frames.banked (frames : Frames) (name : String) := frames.banks.contains name

/-- Count the private identities an arm receives at its launch. -/
def Frames.forkLocals (frames : Frames) (name : String) : Nat :=
  if frames.reportBanks then frames.privateBanks.getD name 0 else 0

def Frames.reserves (frames : Frames) (name : String) : Bool :=
  frames.arms.contains name && frames.forkLocals name != 0

def Frames.lower (optimized : Optimizer.Program) (root : String) (inputs : InputPlan) (faulty : Std.HashSet String) (observe : Bool) (freshBanks := true)
    (reportBanks := false) : Frames := Id.run do
  let graph := optimized.graph
  let saves := !freshBanks || graph.procs.any fun p => p.code.any fun i => i matches .step (.bank (.save ..)) ..
  let procedures := graph.proceduresByName
  let mut frames : Frames := {reportBanks, saved := optimized.saved, silent := optimized.silent}
  let mut movesOnly := reportBanks && !saves
  let mut callers : Std.HashMap String (List String) := {}
  for p in graph.procs do
    let arity := p.decl.args.length
    if let some (.linked w) := p.decl.nativeLeaf then
      if w.banks then
        movesOnly := false
        frames := {frames with banks := frames.banks.insert p.decl.name, runtime := true}
    if let some (name,_) := p.decl.callback then
      movesOnly := false
      callers := callers.alter name fun xs => some (p.decl.name :: xs.getD [])
    for ins in p.code do
      if let .step op _ _ := ins then
        if let .call name .. := op then
          callers := callers.alter name fun xs => some (p.decl.name :: xs.getD [])
        let needsBank := BankEffects.needsBank arity (observe || reportBanks) saves op
        if op matches .protocol (.recvWord ..) | .protocol (.sendWord ..) | .protocol (.channel _) then
          frames := {frames with channel := true}
        if needsBank then
          unless op matches .move .. do movesOnly := false
          frames := {frames with banks := frames.banks.insert p.decl.name}
        let callsRuntime := op matches .bank (.copy ..) | .bank (.views ..) | .choice | .protocol _
        if needsBank || callsRuntime then frames := {frames with runtime := true}
  -- In a fresh service whose only bank effects are exchanges, follow each
  -- reported row. A successful walk rules out moves of all its aliases.
  if movesOnly && !frames.banks.isEmpty then
    if let some q := procedures[root]? then
      let rows := (List.range q.decl.args.length).map fun i => (ProcInstance.mk root [], i)
      let follow := BankEffects.forwarding graph.methods (BankEffects.index procedures)
      if (Analysis.Reachable.reachableFromRoots rows follow).isOk then
        frames := {frames with banks := {}}
  -- Each reached activation contributes its locals to the service's bank
  -- sequence. An earlier helper can affect a later allocation's identity
  -- even when the helper itself never allocates.
  let countLocals := reportBanks && !frames.banks.isEmpty
  if countLocals then
    for p in graph.procs do
      for pc in Parallel.gates p do
        if let .ok s := Parallel.site p pc then
          frames := {frames with arms := (frames.arms.insert s.left.name).insert s.right.name}
    -- Fork arms take a preassigned interval. A direct resident adapter
    -- skips the ordinary activation. Keep their physical frames.
    for name in frames.arms.toList ++ graph.residentEdits.map Prod.fst do
      if let some p := procedures[name]? then
        unless p.decl.locals.isEmpty do
          frames := {frames with banks := frames.banks.insert name}
  let mut pending := frames.banks.toList
  for _ in [:graph.procs.length] do
    let name :: rest := pending | break
    pending := rest
    for caller in callers.getD name [] do
      unless frames.banked caller do
        frames := {frames with banks := frames.banks.insert caller}
        pending := caller :: pending
  for p in graph.procs do
    if (countLocals || frames.banked p.decl.name) && !p.decl.locals.isEmpty then
      frames := {frames with privateBanks := frames.privateBanks.insert p.decl.name p.decl.locals.length}
    unless p.decl.locals.isEmpty do continue
    for h : pc in [:p.code.size] do
      let ins := p.code[pc]
      let .step (.call name _ actuals []) .. := ins | continue
      unless p.decl.body[pc]!.tailCall && actuals == List.range p.decl.args.length do continue
      let some callee := procedures[name]? | continue
      let signature := fun (q : CheckedProc) => q.decl.args.map fun s => (s.ty, s.live && s.ty.isBorrowed)
      let same := frames.banked p.decl.name == frames.banked name &&
        inputs.getD p.decl.name [] == inputs.getD name [] && signature p == signature callee &&
        faulty.contains name == faulty.contains p.decl.name
      let transfer := if name == p.decl.name then Tail.restart else if same then .sameABI else .direct
      frames := {frames with tails := frames.tails.insert (p.decl.name,pc) transfer}
  return frames

/-- Observed rows own receipt lists. In a production frame only banks that
    may hold saved words need disposal. Private rows start after the formals. -/
def Frames.dispose (frames : Frames) (name rows : String) (first count : Nat) : List String :=
  let saved := (frames.saved.getD name []).filter fun i => first ≤ i && i < first + count
  let all := s!"  vv_rt_dispose({rows}, {count});"
  if count == 0 then []
  else if saved.length == count then [all]
  else ["#if VIVE_OBSERVE", all] ++ (if saved.isEmpty then [] else ["#else"] ++
    saved.map fun i => s!"  vv_rt_forget_saved(&{rows}[{i-first}]);") ++ ["#endif"]

end Vive.Core.Native
