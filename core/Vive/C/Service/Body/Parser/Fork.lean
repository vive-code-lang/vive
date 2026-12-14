-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Trampoline
import Vive.C.Service.Body.Parser.Calls

/-!
Parse the parent's frame initializer, creation policy, two invocations,
join or serial fallback, and its four status-dependent branches. The
thread function and every captured field refer to the parsed trampoline.
-/
namespace Vive.C.Service.Body.Parser

open Mapped.Body (Variable Vars)
open Scalar (Tokens)
open Read (skip after accept named number)

open Vive.C.Service.Banks.Calling (Start)
open Scalar.Parser (jump)

private def arm (vs : Vars) : Parse Arm := do
  let (entry,target) ← start "frame.pair"
  let call ← callArgs vs target
  skip (if entry == .claim then ");" else ";")
  return ⟨call,entry⟩

private def argumentFor (vs : Vars) (v : Variable) : Parse Actual := do
  let arg ← actual vs
  skip ","
  match arg with
  | .reference i => guard (v.pointer && vs.type? i == some v.ty)
  | .projected _ => guard v.pointer
  | .read i => guard (!v.pointer && vs.type? i == some v.ty)
  | .value _ => guard (!v.pointer && v.ty == .word)
  return arg

private def capture (t : Trampoline) (vs : Vars) : Parse (Arm × Nat) := do
  skip "frame = {"
  let rows ← if t.banked then banks <* skip "," else pure .none
  let args ← t.fields.mapM (argumentFor vs)
  if t.channel then skip "vive_channel_local,"
  let count ← if t.pair then after "{" number <* skip ",0}," else pure 0
  skip "false };"
  let call : Call := {symbol := t.worker,rows,args,yes := "",no := ""}
  return (⟨call,t.start⟩,count)

def createCode (name : String) := "pthread_create(&thread, NULL, " ++ name ++ ", &frame)"

def waitCode := "if (pthread_join(thread, NULL)) abort();"

private def creation (name : String) : Parse LaunchMode := do
  unless ← accept "pthread_t thread;" do return .direct
  let create := createCode name
  if ← accept ("bool started = !" ++ create ++ ";") then return .fallback
  skip ("if (" ++ create ++ ")")
  if ← accept "_Exit(70);" then return .required
  return .conditional (← jump)

private def sync (vs : Vars) (mode : LaunchMode) (channel : Bool) (right : Arm) : Parse Unit := do
  let inherit := if channel then "vive_channel_local = frame.channel;" else ""
  let wait := waitCode ++ inherit
  if mode == .direct || mode == .fallback then
    if mode == .fallback then skip ("if (started) {" ++ wait ++ "} else {")
    guard ((← after (inherit ++ "frame.ok =") (arm vs)) == right)
    if mode == .fallback then skip "}"
  else skip wait

private def edges : Parse (String × String) := do
  return (← after "if (frame.ok)" jump, ← jump)

structure ForkParts where
  site : Fork
  trampoline : Trampoline
  declaring : Tokens
  waiting : Tokens

def forkParts (helpers : List Trampoline) (vs : Vars) : Parse ForkParts := do
  let frame ← after "{" named
  let some t := helpers.find? (·.frame == frame) | failure
  let (right,pending) ← capture t vs
  let declaring ← get
  let mode ← creation t.name
  let left ← after "bool left_ok =" (arm vs)
  guard (t.pair == (left.start != .direct))
  let waiting ← get
  sync vs mode t.channel right
  let (both,leftOnly) ← after "if (left_ok) {" edges
  let (rightOnly,neither) ← after "}" edges
  skip "}"
  let site : Fork := {left,right,mode,pending,channel := t.channel,both,leftOnly,rightOnly,neither}
  return ⟨site,t,declaring,waiting⟩

def forkBlock (helpers : List Trampoline) (vs : Vars) : Parse Block := do
  return ⟨[],.fork (← forkParts helpers vs).site⟩

end Vive.C.Service.Body.Parser
