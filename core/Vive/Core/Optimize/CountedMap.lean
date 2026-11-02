-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IdentityMap.Plan
import Vive.Core.LowWordPlan
import Vive.Core.StoredWordPlan

namespace Vive.Core.CountedMap

/-- A successful return from this mapper executes these operations in order. -/
private def modularOps? (mapper : CheckedProc) : Option (List Op) := Id.run do
  if mapper.decl.foreignSymbol.isSome then return none
  let mut ops := []
  for pc in [:mapper.code.size] do
    match mapper.code[pc]! with
    | .ret ok => return if ok then some ops.reverse else none
    | .step op next _ =>
      if next != pc + 1 then return none
      match op with
      | .set .. => pure ()
      | .bin fn .. => if !LowWord.modular fn then return none
      | _ => return none
      ops := op :: ops
    | _ => return none
  return none

/-- Compare only width-bounded values in an ordered mapper. A scalar tail call
    forwards bounds into its helper without changing the real call or its ABI. -/
private def orderedLane (program : Checked) (width : Nat) :
    Nat → CheckedProc → StoredWord.Bounds → Option String
  | 0, _, _ => none
  | fuel + 1, mapper, initial => Id.run do
    if mapper.decl.foreignSymbol.isSome then return none
    let mut bounds := initial
    let mut movesOnly := true
    let mut ordered := false
    let fits := fun facts arg => StoredWord.argBound facts arg ≤ width
    for pc in [:mapper.code.size] do
      match mapper.code[pc]! with
      | .ret ok => return if ok && ordered && fits bounds (.reg 0) then some mapper.decl.name else none
      | .step op next _ =>
        if next != pc + 1 then return none
        match op with
        | .set .. => pure ()
        | .bin .shr _ _ (.lit _) => movesOnly := false
        | .bin fn .. =>
          if !LowWord.modular fn then return none
          movesOnly := false
        | .select cmp _ x y t v =>
          let narrow := if StoredWord.selectsMin cmp x y t v then fits bounds x || fits bounds y
            else StoredWord.selectsMin cmp x y v t && fits bounds x && fits bounds y
          unless narrow do return none
          movesOnly := false
          ordered := true
        | .call name [] args [] =>
          if !movesOnly || args.head? != some 0 then return none
          let some (.ret true) := mapper.code[next]? | return none
          let some callee := program.findProc? name | return none
          if callee.decl.args.length != args.length ||
              !callee.decl.args.all (fun slot => slot.ty == .word && slot.live &&
                callee.decl.yes.contains slot.name) then return none
          let mut entry := StoredWord.entry callee
          for (slot, i) in args.zipIdx do
            entry := entry.setIfInBounds i (bounds[slot]?.getD 0)
          return orderedLane program width fuel callee entry
        | _ => return none
        bounds := StoredWord.transfer bounds op true
      | _ => return none
    return none

structure Call where
  pc : Nat
  op : Op
  sample : Nat
  argument : Nat
  success : Nat
  refusal : Nat
  oversized : Nat

/-- The matched scalar body has one call. Only terminal refusals can leave
    the counted loop without restoring all its private scalar temporaries. -/
private def callAt? (proc : CheckedProc) (pc : Nat) : Option Call := do
  let .step (op@(.call _ [] [sample,argument] [])) success refusal ← proc.code[pc]? | none
  let .step (.cmp .le (.reg checked) (.lit _)) _ oversized ← proc.code[success]? | none
  guard (sample == checked)
  let .ret false ← proc.code[refusal]? | none
  let .ret false ← proc.code[oversized]? | none
  return ⟨pc,op,sample,argument,success,refusal,oversized⟩

structure Selection where
  name : String
  spec : MapSpec
  head : Nat
  body : IdentityMap.Body
  call : Call
  orderedHelper : Option String := none
  guardCapture : Bool := false

/-- A map that fits only under a bound on its capture tests that bound once.
    Larger captures take the original checked loop, including its first refusal. -/
def plan (program : Checked) : List Selection := program.procs.filterMap fun row => do
  let spec ← row.decl.byteMap
  guard (!spec.reverseInput && spec.capture == some .word)
  let args : List Ty := if spec.inPlace then [.mutbytes,.word,.word] else [.bytes,.mutbytes,.word,.word]
  guard (row.decl.args.map (·.ty) == args)
  let (head,b) ← (List.range row.code.size).findSome? fun pc =>
    (IdentityMap.matchBody row spec pc).map fun b => (pc,b)
  let .step _ start _ ← row.code[head]? | none
  let offset ← (List.range (row.code.size - start)).find? fun i =>
    match row.code[start+i]? with
    | some (.step (.call ..) ..) => true
    | _ => false
  let call ← callAt? row (start+offset)
  let selected : Selection := {name := row.decl.name, spec, head, body := b, call}
  let mapper ← program.findProc? spec.mapper
  let initial := (StoredWord.entry mapper).setIfInBounds 0 (StoredWord.encode spec.input.maxValue.toNat)
  let limit := spec.output.maxValue.toNat
  if let some ops := modularOps? mapper then
    if StoredWord.resultBound initial ops ≤ limit then return selected
    let guarded := initial.setIfInBounds 1 (StoredWord.encode limit)
    guard (StoredWord.resultBound guarded ops ≤ limit)
    return { selected with guardCapture := true }
  let helper ← orderedLane program (min spec.output.maxValue.toNat 65535) program.procs.length mapper initial
  return { selected with orderedHelper := some helper }


end Vive.Core.CountedMap
