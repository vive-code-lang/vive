-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Checker

namespace Vive.MapVisitChecker.Lower

/-- This experiment lowers one closed scope on an owned sparse table. Every
    advance has both continuations, including the partially traversed case. -/
inductive Body where
  | done (visits : Nat)
  | act (op : Op) (rest : Body)
  | advance (it dst : Nat) (present exhausted : Body)
  | acquire (dst tag : Nat) (success refusal : Body)

private def Body.locals : Body → List String
  | .done _ => []
  | .act (.extract _ dst) tail => s!"v{dst}:Duty" :: tail.locals
  | .act _ tail => tail.locals
  | .advance _ dst yes no =>
    [s!"i{dst}:word",s!"e{dst}:Duty"] ++ yes.locals ++ no.locals
  | .acquire dst _ yes no =>
    [s!"v{dst}:Duty","acquire_tag:word"] ++ yes.locals ++ no.locals

private def lower (c : Context) (label : String) : Body → Except String (List String)
  | .done visits => do
    unless discharged c [0] do throw "a loan or owner remains at scope exit"
    return [s!"{label}: set seen {visits}","  return ok"]
  | .act op rest => do
    let some checked := infer c op | throw "operation has no typing derivation"
    let body ← lower checked.1.success (label ++ "s") rest
    let code ← match op with
      | .openMap 0 => pure "set pos 0"
      | .close 0 => pure ("jump " ++ label ++ "s")
      | .extract loan dst => pure s!"move e{loan} v{dst}"
      | .fill loan src => pure s!"move v{src} e{loan}"
      | .dischargeOwner src => pure s!"call discard_duty v{src} -> {label}s {label}s"
      | .settle 0 loan => pure s!"slots.put cells i{loan} e{loan} else {label}"
      | _ => throw "the synchronous table lowering needs one backing and explicit advance branches"
    return (label ++ ": " ++ code) :: body
  | .advance it dst yes no => do
    let some checked := infer c (.advance it dst) | throw "cannot issue this entry"
    let some refused := checked.1.refusal | throw "advance needs a refusal edge"
    let present ← lower checked.1.success (label ++ "y") yes
    let exhausted ← lower refused (label ++ "n") no
    return [s!"{label}: slots.find i{dst} cells pos cap",
      s!"  slots.take cells i{dst} e{dst} else {label}n",
      s!"  add pos i{dst} 1"] ++ present ++ exhausted
  | .acquire dst tag yes no => do
    let some checked := infer c (.acquire dst) | throw "acquisition needs a vacant result"
    let some refused := checked.1.refusal | throw "acquisition needs a refusal edge"
    let acquired ← lower checked.1.success (label ++ "y") yes
    let recovered ← lower refused (label ++ "n") no
    return [s!"{label}: set acquire_tag {tag}",
      s!"  call make_duty acquire_tag v{dst} -> {label}y {label}n"] ++ acquired ++ recovered

private def acts (ops : List Op) (rest : Body) := ops.foldr Body.act rest

def swapTwo : Body :=
  .act (.openMap 0) (.advance 0 2 (.advance 0 3
    (acts [.extract 2 4,.extract 3 5,.fill 2 5,.fill 3 4,.settle 0 3,.settle 0 2,.close 0] (.done 2))
    (acts [.settle 0 2,.close 0] (.done 1))) (.act (.close 0) (.done 0)))

def replaceFirst : Body :=
  let closeBoth := acts [.settle 0 3,.settle 0 2,.close 0] (.done 2)
  let replace := .acquire 6 90
    (acts [.fill 2 6,.fill 3 5,.dischargeOwner 4] closeBoth)
    (acts [.fill 2 4,.fill 3 5] closeBoth)
  .act (.openMap 0) (.advance 0 2 (.advance 0 3
    (acts [.extract 2 4,.extract 3 5] replace)
    (acts [.settle 0 2,.close 0] (.done 1))) (.act (.close 0) (.done 0)))

def render (name : String) (body : Body) : Except String String := do
  let instructions ← lower { locals := [(0,.map)] } "entry" body
  let locals := ["cap:word","pos:word"] ++ body.locals.eraseDups
  return String.intercalate "\n" ([s!"private proc {name} in cells:slots<Duty> seen?:word ok cells seen err cells",
    "  locals " ++ String.intercalate " " locals, "  slots.capacity cap cells"] ++ instructions ++ ["end",""])

end Vive.MapVisitChecker.Lower

#eval show IO Unit from do
  IO.print (← IO.ofExcept (Vive.MapVisitChecker.Lower.render "swap_pair" Vive.MapVisitChecker.Lower.swapTwo))
  IO.print (← IO.ofExcept (Vive.MapVisitChecker.Lower.render "replace_pair" Vive.MapVisitChecker.Lower.replaceFirst))
