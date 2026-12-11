-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Scheduled.Proof

/-! Build projected call routes from the same symbolic values
    as the ordinary dialogue reader. A library can identify
    its boundary at a return, a loop or an observed instruction. -/
namespace Vive.Core.Reference.Library.Dialogue.Scheduled

open Interleaving.CallTree (Eval Observe Quiet)
open Interleaving.Hosted (Driver)
open Vive.Memory (Interleave)
variable {o : Observe α} {d : Driver σ} {e : Env}

variable {end_ : Ending α}

abbrev Local (o : Observe α) (p : Checked) (q : CheckedProc) (end_ : Ending α) :=
  (pc : Nat) → (s : Cells) → Option (At o p q pc s end_)

def terminal : Local o p q return_ := fun pc _ =>
  match here : q.code[pc]? with
  | some (.ret _) => some (.done here q.decl.args.length)
  | _ => none

private def one (silent : Quiet o) (ports : Ports) (next : Local o p q end_) : Local o p q end_ := fun pc s => do
  match here : q.code[pc]? with
  | some (.step (.call name _ args []) y n) =>
    let r ← ports (.procedure name)
    match found : Machine.findProc p name with
    | .error _ => none
    | .ok callee =>
      if plain : callee.decl.nativeLeaf.isNone ∧ r.covers args.length then
        let frame := ReplyFrame.prepare s args
        let left ← next y (frame.receive r.yes)
        let right ← next n (frame.receive r.no)
        return .call here found (by simpa using plain.1) plain.2 (fun | true => left | false => right)
      none
  | some (.step (.cmp _ a b) y n) =>
    let ⟨_,ha⟩ ← Adapter.Reader.number s a
    let ⟨_,hb⟩ ← Adapter.Reader.number s b
    return .branch here silent ha hb (← next y s) (← next n s)
  | _ => none

private def walk (silent : Quiet o) (ports : Ports) (rules : Local o p q end_ → Local o p q end_) :
    Nat → Local o p q end_
  | 0,_,_ => none
  | n+1,pc,s => do
    let probe := scan (localReader p) q q.code.size pc s
    let next := walk silent ports rules n
    let here ← rules next probe.pc probe.slots <|> one silent ports next probe.pc probe.slots
    return probe.plan silent here

abbrev Summary (o : Observe α) (p : Checked) (q : CheckedProc) (s : Cells) (end_ : Ending α) :=
  Plan o p (Adapter.entry world q s) end_

def summarize? (silent : Quiet o) (ports : Ports) (p : Checked) (q : CheckedProc) (s : Cells)
    (rules : Local o p q end_ → Local o p q end_) : Option (Summary o p q s end_) := do
  let pre ← entry? (localReader p) q s
  let here ← walk silent ports rules q.code.size pre.pc pre.slots
  return pre.plan silent here

end Vive.Core.Reference.Library.Dialogue.Scheduled
