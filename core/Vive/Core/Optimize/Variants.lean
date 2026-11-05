-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow
import Vive.Core.IR.Program

namespace Vive.Core.Optimizer.Variants

/-- Possible tags of a demanded local. Construction and failed matches refine
    the set. Writes, calls and joins use the same conservative transfer for all
    variants, including variants received from a separately compiled caller. -/
def decisions (records : List Record) (p : CheckedProc) : Array (Option Bool) := Id.run do
  let slots := p.code.foldl (init := []) fun xs ins => match ins with
    | .step (.caseOf i ..) .. => xs.insert i
    | _ => xs
  if slots.isEmpty then return #[]
  let mut out := Array.replicate p.code.size none
  for i in slots do
    let .named name _ := p.decl.slots[i]!.ty.referent | continue
    let some r := records.find? (·.name == name) | continue
    let all := (1 <<< r.cases.length) - 1
    let edges := fun pc (tags : Nat) => match p.code[pc]! with
      | .jump dst => [(dst,tags)]
      | .step op yes no => Id.run do
        if let .caseOf src tag _ borrowed := op then
          if src == i then
            let arm := 1 <<< tag
            let missed := tags ^^^ (tags &&& arm)
            return (if tags &&& arm == 0 then [] else [(yes,if borrowed then arm else all)]) ++ (if missed == 0 then [] else [(no,missed)])
        let writes := op.foldOperands false (fun changed role j => changed || (j == i &&
          !(role matches .address | .read))) (fun b _ => b)
        let after := match op with
          | .inject dst tag _ => if i == dst then 1 <<< tag else if writes then all else tags
          | _ => if writes then all else tags
        return [(yes,after)] ++ (if op.canTakeFailure then [(no,if op matches .call .. then after else tags)] else [])
      | _ => []
    let some facts := Analysis.forward p.code.size all (· ||| ·) edges | continue
    for h : pc in [:p.code.size] do
      let .step (.caseOf src tag _ _) .. := p.code[pc] | continue
      let some possible := facts[pc]! | continue
      if src != i then continue
      let selected := 1 <<< tag
      if possible == selected then out := out.set! pc (some true)
      else if possible &&& selected == 0 then out := out.set! pc (some false)
  return out

end Vive.Core.Optimizer.Variants
