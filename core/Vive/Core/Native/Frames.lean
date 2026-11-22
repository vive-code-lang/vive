-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.Optimize.Inputs
import Vive.Core.Optimize.Pipeline

namespace Vive.Core.Native

inductive Tail where
  | restart | sameABI | direct
  deriving BEq, Inhabited

/-- Data slots use the types in the checked IR. A worker also takes bank
    addresses when it or a callee can observe allocation identity or saved words. -/
structure Frames where
  banks : Std.HashSet String := {}
  runtime : Bool := false
  channel : Bool := false
  mayWait : Bool := false
  silent : Std.HashMap String Bool := {}
  saved : Std.HashMap String (List Nat) := {}
  privateBanks : Std.HashMap String Nat := {}
  tails : Std.HashMap (String × Nat) Tail := {}
  deriving Inhabited

def Frames.banked (frames : Frames) (name : String) := frames.banks.contains name

def Frames.lower (optimized : Optimizer.Program) (inputs : InputPlan) (faulty : List String) (observe : Bool) (freshBanks := true) : Frames := Id.run do
  let graph := optimized.graph
  let saves := !freshBanks || graph.procs.any fun p => p.code.any fun i => i matches .step (.bank (.save ..)) ..
  let procedures := graph.proceduresByName
  let mut frames : Frames := {saved := optimized.saved, silent := optimized.silent}
  let mut callers : Std.HashMap String (List String) := {}
  for p in graph.procs do
    if let some (.linked w) := p.decl.nativeLeaf then
      if w.banks then frames := {frames with banks := frames.banks.insert p.decl.name, runtime := true}
    if let some (name,_) := p.decl.callback then
      callers := callers.alter name fun xs => some (p.decl.name :: xs.getD [])
    for ins in p.code do
      if let .step op _ _ := ins then
        if let .call name .. := op then
          callers := callers.alter name fun xs => some (p.decl.name :: xs.getD [])
        let needsBank := match op with
          | .bank (.save ..) | .bank (.restore ..) => true
          | .bank .cleanup => saves
          | .alloc .. | .fromWords .. | .reserve .. | .move .. => observe || saves
          | _ => false
        match op with
        | .protocol (.recvWord wait _) | .protocol (.sendWord wait _)
        | .protocol (.channel (.send wait _)) | .protocol (.channel (.recv wait _)) =>
          frames := {frames with channel := true, mayWait := frames.mayWait || wait}
        | .protocol (.channel _) => frames := {frames with channel := true}
        | .protocol (.publication .poll) => frames := {frames with mayWait := true}
        | _ => pure ()
        if needsBank then frames := {frames with banks := frames.banks.insert p.decl.name}
        let callsRuntime := op matches .bank (.copy ..) | .bank (.views ..) | .choice | .protocol _
        if needsBank || callsRuntime then frames := {frames with runtime := true}
  let mut pending := frames.banks.toList
  for _ in [:graph.procs.length] do
    let name :: rest := pending | break
    pending := rest
    for caller in callers.getD name [] do
      unless frames.banked caller do
        frames := {frames with banks := frames.banks.insert caller}
        pending := caller :: pending
  for p in graph.procs do
    if frames.banked p.decl.name && !p.decl.locals.isEmpty then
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
  let all := s!"  vive_dispose({rows}, {count});"
  if count == 0 then []
  else if saved.length == count then [all]
  else ["#if VIVE_OBSERVE", all] ++ (if saved.isEmpty then [] else ["#else"] ++
    saved.map fun i => s!"  vive_forget_saved(&{rows}[{i-first}]);") ++ ["#endif"]

end Vive.Core.Native
