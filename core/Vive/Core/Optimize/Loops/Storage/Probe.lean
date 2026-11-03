-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core.Loops.Storage

/-- Field numbers refer to a concrete checked nominal record. -/
structure Schema where
  record : Ty
  cells : Nat
  words : Nat
  mask : Nat
  deriving BEq, Repr, Inhabited

structure Probe where
  schema : Schema
  root : Nat
  metadata : Nat
  cell : Nat
  predecessor : Nat
  index : Nat
  /-- The exit binds the actual predecessor and linked index. A consumer of
  the exit facts additionally checks how each refusal obtained its sentinel. -/
  returnsEdge : Bool
  deriving BEq, Repr, Inhabited

private abbrev SOp := Operation SSA.Binding SSA.Word

private def word : SSA.Word → Option SSA.Value
  | .literal n => some (.literal n)
  | .use v => some v
  | .load _ => none

private def definition (p : CheckedProc) (v : SSA.Value) : Option (Nat × SOp) := do
  let .result pc _ true := v | none
  let site ← p.graph.sites[pc]?
  guard (site.results.contains v)
  let .step op .. := site.instruction | none
  return (pc,op)

private def fieldOf (p : CheckedProc) (slot : Nat) : Option (Nat × Nat) := do
  -- A shared field reference can be reused only when all its definitions
  -- project this same field of the same incoming record.
  let mut result := none
  for ins in p.code do
    if let .step op .. := ins then
      if let .borrowField dst root field := op then
        if dst == slot then
          if let some old := result then guard (old == (root,field))
          result := some (root,field)
      else if !(op matches .drop .. | .clear ..) then
        guard (op.foldOperands true (fun ok role i =>
          ok && (i != slot || role == .read)) (fun ok _ => ok))
  result

def readsStorageOnly (callReadsOnly : String → Bool) : Instr → Bool
  | .jump _ | .ret _ | .fault => true
  | .step (.call name ..) .. => callReadsOnly name
  | .step op .. => op matches .set .. | .bin .. | .cmp .. | .select .. |
      .scalar .. | .boolEq .. | .borrowLocal .. | .borrowField .. | .readRef .. |
      .load .. | .borrowCell .. | .relateRefs .. | .drop .. | .clear ..

/-- A false zero-test edge must be taken before borrowing the candidate.
Removing that edge from the reachable CFG checks dominance independently of
instruction layout. -/
private def reachesWithout (p : CheckedProc) (start stop gate admitted : Nat) : Bool := Id.run do
  let mut seen := Array.replicate p.code.size false
  let mut work := [start]
  while !work.isEmpty do
    let pc :: rest := work | break
    work := rest
    if pc == stop then return true
    unless seen[pc]! do
      seen := seen.set! pc true
      let next := Instr.successors p.code[pc]!
      work := (if pc == gate then next.filter (· != admitted) else next) ++ work
  return false

private def guardedNonzero (p : CheckedProc) (value : SSA.Value) (load site : Nat) : Bool := Id.run do
  for pc in [:p.graph.sites.size] do
    let .step (.cmp .eq a b) yes no := p.graph.sites[pc]!.instruction | continue
    unless yes != no && ((word a == some value && word b == some (.literal 0)) ||
      (word b == some value && word a == some (.literal 0))) do continue
    unless reachesWithout p load site pc no do return true
  return false

private def addOne (p : CheckedProc) (v : SSA.Value) : Option SSA.Value := do
  let (_, .bin .add _ a b) ← definition p v | none
  if word a == some (.literal 1) then word b
  else if word b == some (.literal 1) then word a
  else none

private def masked (p : CheckedProc) (v : SSA.Value) : Option (SSA.Value × SSA.Value) := do
  let (_, .bin .band _ a b) ← definition p v | none
  return (← word a, ← word b)

private def linkedIndex (p : CheckedProc) (index : SSA.Value) : Option SSA.Value := do
  let (_, .bin .sub _ link minus) ← definition p index | none
  guard (word minus == some (.literal 1))
  word link

private def readLink (p : CheckedProc) (link : SSA.Value) : Option (Nat × Nat × SSA.Value) := do
  let (load, .load _ directory before) ← definition p link | none
  return (load,directory.home,← word before)

private def maskOfCursor (p : CheckedProc) (pred index : SSA.Value) (load borrow : Nat) : Option SSA.Value := do
  let incoming ← p.graph.parameters.find? (·.value == pred)
  let .step _ ok no := p.code[borrow]! | none
  guard (ok != no)
  let mut masks := #[]
  let mut seeds := #[]
  for (edge,v) in incoming.incoming do
    if let some ab := masked p v then seeds := seeds.push ab
    else
      let .from back _ := edge | none
      guard (!reachesWithout p load back borrow ok)
      let (_, .bin .add _ a b) ← definition p v | none
      let (a,b) := (← word a, ← word b)
      let dirs ← if a == index then some b else if b == index then some a else none
      masks := masks.push (← addOne p dirs)
  let mask ← masks[0]?
  guard (!seeds.isEmpty && masks.all (· == mask) && seeds.all fun (a,b) => a == mask || b == mask)
  return mask

private def fields (p : CheckedProc) (arena directory : Nat) (mask : SSA.Value) : Option (Nat × Schema) := do
  let (_, .readRef _ maskRef) ← definition p mask | none
  let slots := p.decl.slots
  guard ((← slots[arena]?).ty matches .ref (.slots _))
  guard ((← slots[directory]?).ty == .ref .owner && (← slots[maskRef.home]?).ty == .ref .word)
  let (root,maskField) ← fieldOf p maskRef.home
  let (a,cells) ← fieldOf p arena
  let (b,words) ← fieldOf p directory
  guard (a == root && b == root && cells != words && words != maskField && cells != maskField)
  let .ref record := (← p.decl.args[root]?).ty | none
  guard ((record matches .named ..) && (← p.decl.args[root]?).live)
  guard (p.code.all fun ins => match ins with
    | .step op .. => op.foldOperands true (fun yes role i =>
        yes && (i != root || role == .read || role == .clear)) (fun yes _ => yes)
    | _ => true)
  return (root,⟨record,cells,words,maskField⟩)

private def returnsWord (site : SSA.Site) (i : Nat) := (site.returns.find? (·.home == i)).map (·.value)

private def refusalFrom (p : CheckedProc) (pred mask link original : SSA.Value)
    (incoming : Array (List (Nat × SSA.Exit))) : Nat → Nat → SSA.Value → Bool
  | 0,_,_ => false
  | n+1,pc,v => incoming[pc]!.all fun (src,exit) => Id.run do
    let v := (p.graph.arguments[SSA.Edge.from src exit]?.bind (fun xs => xs.lookup v)).getD v
    let ins := p.graph.sites[src]!.instruction
    match ins with
    | .step (.cmp .eq a b) yes no =>
      unless exit == .success && yes != no do return false
      let tested := if word a == some (.literal 0) then word b
        else if word b == some (.literal 0) then word a else none
      return (tested == some link && v == pred) || (tested == some mask && v == original)
    | .jump _ | .step (.drop _) .. | .step (.clear _) .. => return refusalFrom p pred mask link original incoming n src v
    | _ => return false

private def returnEdges (p : CheckedProc) (load borrow : Nat) (pred mask link index : SSA.Value) : Bool := Id.run do
  let some predHome := pred.home? | return false
  let some indexHome := index.home? | return false
  let .step _ success refusal := p.code[borrow]! | return false
  unless success != refusal do return false
  let some param := p.graph.parameters.find? (·.value == pred) | return false
  let seeds := param.incoming.filterMap fun (_,v) => if (masked p v).isSome then some v else none
  let [seed] := seeds | return false
  let mut incoming := Array.replicate p.code.size []
  for src in [:p.code.size] do
    for (dst,exit) in SSA.successors p.code[src]! do incoming := incoming.modify dst ((src,exit) :: ·)
  for pc in [:p.code.size] do
    let .ret ok := p.code[pc]! | continue
    let site := p.graph.sites[pc]!
    let some v := returnsWord site predHome | return false
    if ok then
      unless v == pred && returnsWord site indexHome == some index &&
          !reachesWithout p 0 pc borrow success && !reachesWithout p load pc borrow success do return false
    else
      unless refusalFrom p pred mask link seed incoming p.code.size pc v do return false
  return true

private def queryAt? (p : CheckedProc) (pc : Nat) : Option Probe := do
  let .step (.borrowCell _ arena subscript) .. := p.graph.sites[pc]!.instruction | none
  let index ← word subscript
  let link ← linkedIndex p index
  let (load,directory,pred) ← readLink p link
  let mask ← maskOfCursor p pred index load pc
  let (root,schema) ← fields p arena.home directory mask
  guard (guardedNonzero p link load pc)
  return ⟨schema,root,load,pc,← pred.home?,← index.home?,returnEdges p load pc pred mask link index⟩

def Probe.find? (p : CheckedProc) (callReadsOnly : String → Bool := fun _ => false) : Option Probe := do
  guard (p.code.any (fun i => i matches .step (.borrowCell ..) ..) && p.code.all (readsStorageOnly callReadsOnly))
  let mut found := none
  for pc in [:p.code.size] do
    if let some probe := queryAt? p pc then
      guard found.isNone
      found := some probe
  found

end Vive.Core.Loops.Storage
