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
open Scalar (Tokens Token)

open Vive.C.Service.Banks.Calling (Start)
open Scalar.Parser (jump)

private def arm (vs : Vars) : Parse Arm := fun ts => do
  let ((entry,target),ts) ← start "frame.pair" ts
  let (call,ts) ← callHead vs (.name target :: .symbol "(" :: ts)
  let tail ← consume (if entry == .claim then ");" else ";") ts
  return (⟨call,entry⟩,tail)

private def argumentsFor (vs : Vars) : List Variable → Parse (List Actual)
  | [],ts => some ([],ts)
  | v::rest,ts => do
    let (arg,.symbol "," :: ts) ← actual vs ts | none
    match arg with
    | .reference i => guard (v.pointer && vs.type? i == some v.ty)
    | .projected _ => guard v.pointer
    | .read i => guard (!v.pointer && vs.type? i == some v.ty)
    | .value _ => guard (!v.pointer && v.ty == .word)
    let (args,tail) ← argumentsFor vs rest ts
    return (arg::args,tail)

private def capture (t : Trampoline) (vs : Vars) : Parse (Arm × Nat) := fun ts => do
  let ts ← consume "frame = {" ts
  let (rows,ts) ← if t.banked then do
      let (args,.symbol "," :: rest) ← banks ts | none
      pure (args,rest)
    else pure (.none,ts)
  let (args,ts) ← argumentsFor vs t.fields ts
  let ts ← if t.channel then consume "vive_channel_local," ts else some ts
  let (count,ts) ← if t.pair then do
      let .symbol "{" :: .number count :: ts := ts | none
      pure (count,← consume ",0}," ts)
    else pure (0,ts)
  let tail ← consume "false };" ts
  let call : Call := {symbol := t.worker,rows,args,yes := "",no := ""}
  return ((⟨call,t.start⟩,count),tail)

private def creation (name : String) : Parse LaunchMode := fun ts => do
  let some ts := consume "pthread_t thread;" ts | return (.direct,ts)
  let create := "pthread_create(&thread, NULL, " ++ name ++ ", &frame)"
  if let some ts := consume ("bool started = !" ++ create ++ ";") ts then return (.fallback,ts)
  let ts ← consume ("if (" ++ create ++ ")") ts
  if let some ts := consume "_Exit(70);" ts then return (.required,ts)
  let (dst,ts) ← jump ts
  return (.conditional dst,ts)

private def sync (vs : Vars) (mode : LaunchMode) (channel : Bool) (right : Arm) (ts : Tokens) : Option Tokens := do
  let inherit := if channel then "vive_channel_local = frame.channel;" else ""
  let wait := "if (pthread_join(thread, NULL)) abort();" ++ inherit
  let tail ← match mode with
    | .direct => some ts
    | .fallback => consume ("if (started) {" ++ wait ++ "} else {") ts
    | _ => consume wait ts
  if mode != .direct && mode != .fallback then return tail
  let (other,tail) ← arm vs (← consume (inherit ++ "frame.ok =") tail)
  guard (other == right)
  if mode == .fallback then consume "}" tail else some tail

private def edges (ts : Tokens) : Option ((String × String) × Tokens) := do
  let (yes,ts) ← jump (← consume "if (frame.ok)" ts)
  let (no,ts) ← jump ts
  return ((yes,no),ts)

def forkBlock (helpers : List Trampoline) (vs : Vars) : Parse Block := fun ts => do
  let .symbol "{" :: .name frame :: ts := ts | none
  let t ← helpers.find? (·.frame == frame)
  let ((right,pending),ts) ← capture t vs ts
  let (mode,ts) ← creation t.name ts
  let (left,ts) ← arm vs (← consume "bool left_ok =" ts)
  guard (t.pair == (left.start != .direct))
  let ts ← sync vs mode t.channel right ts
  let ((both,leftOnly),ts) ← edges (← consume "if (left_ok) {" ts)
  let ((rightOnly,neither),ts) ← edges (← consume "}" ts)
  let last := Last.fork {left,right,mode,pending,channel := t.channel,both,leftOnly,rightOnly,neither}
  return (⟨[],last⟩,← consume "}" ts)

end Vive.C.Service.Body.Parser
