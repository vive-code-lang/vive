-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.SourceScope

namespace Vive.Core.Check.LoanLiveness

/-- Reads before an operation and definitions on each exit. Failure of a primitive
    preserves its inputs. Calls use the callee's two occupancy signatures. -/
private structure Edge where
  written : Nat := 0
  live : Nat := 0
  deriving Inhabited

private structure Uses where
  read : Nat := 0
  yes : Edge := {}
  no : Edge := {}
  parents : List (Nat × Nat) := []
  deriving Inhabited

private def bit (i : Nat) := 1 <<< i
private def without (set removed : Nat) := set ^^^ (set &&& removed)

private def Edge.define (e : Edge) (i : Nat) (live : Bool) : Edge :=
  ⟨e.written ||| bit i, if live then e.live ||| bit i else e.live⟩

private def uses (callees : Std.HashMap String Proc) (d : Proc) (slots : Array Slot) : Instr → Uses
  | .ret ok => {read := d.args.zipIdx.foldl (fun bits (s,i) =>
      if d.liveOnExit ok s then bits ||| bit i else bits) 0}
  | .step (.call name _ args windows) .. => Id.run do
    let callee := callees.get! name
    let mut info : Uses := {}
    let actual := fun n => (callee.args.findIdx? (·.name == n)).bind (args[·]?)
    for (formal,i) in callee.args.zip args do
      if formal.live then info := {info with read := info.read ||| bit i}
      let returned := fun ok => callee.liveOnExit ok formal
      info := {info with yes := info.yes.define i (returned true), no :=
        if windows.isEmpty then info.no.define i (returned false) else
          {info.no with live := info.no.live ||| (if returned false then bit i else 0)}}
      if slots[i]!.loanFrom.isNone then
        for n in formal.loanFrom.toList ++ formal.otherOrigins do
          if let some parent := actual n then info := {info with parents := (i,parent) :: info.parents}
    return info
  | .step (.endLoans loans) .. =>
    {read := loans.foldl (fun bits i => bits ||| bit i) 0
     yes := loans.foldl (fun e i => e.define i false) ({} : Edge)}
  | .step op .. =>
    let read := fun (u : Uses) i => {u with read := u.read ||| bit i}
    let info := op.foldOperands ({} : Uses) (fun u role i => match role with
      | .read | .address | .actual => read u i
      | .update => {(read u i) with yes := u.yes.define i true}
      | .write => {u with yes := u.yes.define i true}
      | .take => {(read u i) with yes := u.yes.define i false}
      | .clear => {u with yes := u.yes.define i false}) (fun u _ => u)
    let parents := match op with
      | .borrow dst src _ | .borrowCell dst src _ | .openSlice dst src .. | .openSpan dst src .. | .openWindow dst src ..
      | .compactLast dst src | .move src dst => [(dst,src)]
      | .caseOf src _ fields _ => fields.map (·,src)
      | _ => []
    {info with parents := parents.filter fun (i,_) => slots[i]!.ty.isLoan && slots[i]!.loanFrom.isNone}
  | _ => {}

private def parentsOf (d : Proc) (slots : Array Slot) (info : Array Uses) : Array Nat := Id.run do
  let mut parents := Array.replicate slots.size 0
  for (s,i) in d.slots.zipIdx do
    for n in s.loanFrom.toList ++ s.otherOrigins ++ s.secondView.toList do
      if let some j := slots.findIdx? (·.name == n) then parents := parents.modify i (· ||| bit j)
  for u in info do
    for (child,parent) in u.parents do
      parents := parents.modify child (· ||| bit parent)
  return parents

/-- A live scoped value retains its root even on a path that only unwinds.
    Project its possible occupancy forwards before computing backwards uses. -/
private def retainPositions (canRefuse : Op → Bool) (d : Proc) (slots : Array Slot) (mask : Nat)
    (code : Array Instr) (info : Array Uses) : Array Uses := Id.run do
  let positions := slots.toList.zipIdx.foldl (fun bits (s,i) =>
    if mask.testBit i && !s.ty.isLoan && s.loanFrom.isSome then bits ||| bit i else bits) 0
  if positions == 0 then return info
  let entry := d.args.zipIdx.foldl (fun bits (s,i) =>
    if s.live && positions.testBit i then bits ||| bit i else bits) 0
  let mut seen : Array (Option Nat) := Array.replicate code.size none
  let mut work := [(0,entry)]
  while !work.isEmpty do
    let (pc,incoming) := work.head!
    work := work.tail!
    let current := seen[pc]!.getD 0 ||| incoming
    if seen[pc]! == some current then continue
    seen := seen.set! pc (some current)
    let u := info[pc]!
    let after := fun (e : Edge) => without current e.written ||| (positions &&& e.live)
    match code[pc]! with
    | .jump dst => work := (dst,current) :: work
    | .step op yes no =>
      work := (yes,after u.yes) :: work
      if canRefuse op then work := (no,after u.no) :: work
    | _ => pure ()
  return info.mapIdx fun pc u => {u with read := u.read ||| seen[pc]!.getD 0}

/-- Definite last use includes possible parents of live reborrows at joins. -/
private def close (parents : Array (Nat × Nat)) (seed : Nat) : Nat := Id.run do
  let mut bits := seed
  for _ in [:parents.size] do
    let next := parents.foldl (fun b (i,roots) => if b.testBit i then b ||| roots else b) bits
    if next == bits then break
    bits := next
  return bits

private def liveBefore (canRefuse : Op → Bool) (code : Array Instr) (info : Array Uses)
    (parents : Array (Nat × Nat)) : Array Nat := Id.run do
  let mut preds := Array.replicate code.size []
  for (ins,pc) in code.toList.zipIdx do
    for dst in ins.successors do preds := preds.modify dst (pc :: ·)
  let mut live := Array.replicate code.size 0
  let mut work := (List.range code.size).reverse
  while !work.isEmpty do
    let pc := work.head!
    work := work.tail!
    let u := info[pc]!
    let next := match code[pc]! with
      | .step op yes no => without live[yes]! u.yes.written |||
          (if canRefuse op then without live[no]! u.no.written else 0)
      | .jump dst => live[dst]!
      | _ => 0
    let incoming := close parents (u.read ||| next)
    if incoming != live[pc]! then
      live := live.set! pc incoming
      work := preds[pc]! ++ work
  return live

/-- Insert edge-local lifetime ends in the executable graph. A dead reference
    has no destructor. The checker still verifies that every surviving child
    keeps its parent, including on a refusal or backedge. -/
def elaborate (callees : Std.HashMap String Proc) (withoutErr : Std.HashSet String) (d : Proc) (code : Array Instr) : Proc × Array Instr := Id.run do
  if !d.locals.any (·.ty.isLoan) then return (d,code)
  let slots := (ValueInputs.bodyScope d).slots.toArray
  let locals := slots.toList.zipIdx.filterMap fun (s,i) =>
    if i ≥ d.args.length && s.ty.isLoan && s.byteSource.isNone then some i else none
  let mask := locals.foldl (fun b i => b ||| bit i) 0
  let info := code.map (uses callees (ValueInputs.bodyScope d) slots)
  let parents := (parentsOf (ValueInputs.bodyScope d) slots info).toList.zipIdx.filterMap fun (bits,i) =>
    if bits != 0 then some (i,bits) else none
  -- Word calculations and unrelated ownership never change a loan's last use.
  let mut tracked := mask
  for _ in [:parents.length] do
    let more := parents.foldl (fun bits (i,roots) => if roots &&& bits != 0 then bits ||| bit i else bits) tracked
    if more == tracked then break
    tracked := more
  let canRefuse : Op → Bool := fun op => match op with
    | .call name _ _ [] => !withoutErr.contains name
    | _ => op.canTakeFailure
  let info := retainPositions canRefuse d slots tracked code info
  let narrow := fun (e : Edge) => {written := e.written &&& tracked, live := e.live &&& tracked : Edge}
  let info := info.map fun u => {u with read := u.read &&& tracked, yes := narrow u.yes, no := narrow u.no}
  let parents := parents.filterMap fun (i,roots) =>
    if tracked.testBit i && roots &&& tracked != 0 then some (i,roots &&& tracked) else none
  let live := liveBefore canRefuse code info parents.toArray
  let mut ops := code
  let mut lines := d.body
  for (ins,pc) in code.toList.zipIdx do
    let u := info[pc]!
    let edge := fun (dst : Nat) (e : Edge) (ops : Array Instr) (lines : Array Line) =>
      let ends := mask &&& without ((without live[pc]! e.written) ||| e.live) live[dst]!
      if ends == 0 then (dst,ops,lines) else
        let loans := locals.filter (ends.testBit ·)
        let line := {location := d.body[pc]!.location, words := "end loans" :: loans.map (slots[·]!.name) : Line}
        (ops.size,ops.push (.step (.endLoans loans) dst dst),lines.push line)
    match ins with
    | .step op yes no =>
      let (a,body,source) := edge yes u.yes ops lines
      let (b,body,source) := if !canRefuse op then (a,body,source) else edge no u.no body source
      ops := body.set! pc (.step op a b)
      lines := source
    | _ => pure ()
  return ({d with body := lines},ops)

end Vive.Core.Check.LoanLiveness
