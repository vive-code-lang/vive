-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.IR.Program
import Vive.Values.Native.InputPlan
import Vive.Values.Native.WordFlow

namespace Vive.Values.Native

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

def Frames.lower (graph : Checked) (inputs : InputPlan) (faulty : List String) (flows : WordFlow.Plans) (observe : Bool) (freshBanks := true) : Frames := Id.run do
  let saves := !freshBanks || graph.procs.any fun p => p.code.any fun i => i matches .step (.bank (.save ..)) ..
  let procedures := Std.HashMap.ofList (graph.procs.map fun p => (p.decl.name,p))
  let mut frames : Frames := {}
  let mut callers : Std.HashMap String (List String) := {}
  for p in graph.procs do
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
        | .protocol (.inl (.recvWord wait _)) | .protocol (.inl (.sendWord wait _))
        | .protocol (.inl (.channel (.send wait _))) | .protocol (.inl (.channel (.recv wait _))) =>
          frames := {frames with channel := true, mayWait := frames.mayWait || wait}
        | .protocol (.inl (.channel _)) => frames := {frames with channel := true}
        | .protocol (.inr (.inl .poll)) => frames := {frames with mayWait := true}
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
    if saves then
      let slots := (List.range p.decl.slots.length).filter (flows.getD p.decl.name {}).saved
      frames := {frames with saved := frames.saved.insert p.decl.name slots}
    if frames.banked p.decl.name && !p.decl.locals.isEmpty then
      frames := {frames with privateBanks := frames.privateBanks.insert p.decl.name p.decl.locals.length}
    unless p.decl.locals.isEmpty do continue
    for (ins,pc) in p.code.toList.zipIdx do
      let .step (.call name _ actuals []) .. := ins | continue
      unless p.decl.body[pc]!.tailCall && actuals == List.range p.decl.args.length do continue
      let some callee := procedures[name]? | continue
      let signature := fun (q : CheckedProc) => q.decl.args.map fun s => (s.ty, s.live && s.ty.isBorrowed)
      let same := frames.banked p.decl.name == frames.banked name &&
        inputs.getD p.decl.name [] == inputs.getD name [] && signature p == signature callee &&
        faulty.contains name == faulty.contains p.decl.name
      let transfer := if name == p.decl.name then Tail.restart else if same then .sameABI else .direct
      frames := {frames with tails := frames.tails.insert (p.decl.name,pc) transfer}
  if graph.procs.any (fun p => p.code.any (fun i => i matches .step .joinStart ..)) then
    let fuel := graph.procs.foldl (fun n p => n + p.code.size) 0
    for p in graph.procs do
      let mut q := p
      let mut pc : Nat := 0
      for _ in [:fuel] do
        match (q.code[pc]? : Option Instr) with
        | some (.ret ok) => frames := {frames with silent := frames.silent.insert p.decl.name ok}; break
        | some (.jump dst) => pc := dst
        | some (.step (.call name _ _ []) ..) =>
          if !q.decl.body[pc]!.tailCall then break
          let some callee := procedures[name]? | break
          q := callee
          pc := 0
        | _ => break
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

end Vive.Values.Native
