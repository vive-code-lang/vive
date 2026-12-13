-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Templates

/-!
Read the stack frame and its child trampoline as one declaration.
The public symbol, exact field order, optional bank and channel state,
cancellation mask, invocation and publication must all agree.
-/
namespace Vive.C.Service.Body.Parser

open Mapped.Body (Variable Vars)
open Scalar (Tokens Token)

open Vive.C.Service.Banks.Calling (Start)
open Mapped.Body (CType)

structure Trampoline where
  name : String
  worker : String
  banked : Bool
  fields : List Variable
  channel : Bool
  pair : Bool
  start : Start
  deriving Repr

def Trampoline.frame (t : Trampoline) := t.name ++ "_frame"

private def field (index : Nat) : Parse Variable := fun ts => do
  let (v,.symbol ";" :: tail) ← Types.variable true ts | none
  guard (v.name == "s" ++ toString index)
  return ({v with slot := index},tail)

private def fields : Fuel → Nat → Parse (List Variable)
  | .done,_,ts => some ([],ts)
  | .more next,i,ts => do
    let some (v,ts) := field i ts | return ([],ts)
    let (vs,rest) ← fields (next ()) (i+1) ts
    return (v::vs,rest)

/-- Read the callee and the range claim before its regular arguments.
    The comma-expression form still has a closing parenthesis to read. -/
def start (pair : String) : Parse (Start × String) := fun ts => do
  let claim := "vv_rt_pair_first(&" ++ pair ++ ")"
  let (pre,ts) := optionalText ("(" ++ claim ++ ",") ts
  let .name symbol :: .symbol "(" :: ts := ts | none
  guard (symbol.startsWith "vv_rt_p_")
  if let some target := reservedName? symbol then
    guard (!pre)
    let ts ← consume claim ts
    let (offset,ts) := match ts with
      | .symbol "+" :: .number i :: rest => (some i,rest)
      | _ => (none,ts)
    return ((.reserved offset,target),← consume "," ts)
  return ((if pre then .claim else .direct,symbol),ts)

def entryCode (name frame : String) := "static void *" ++ name ++ "(void *arg) { " ++ frame ++ " *frame = arg; " ++
  "if (pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, NULL)) abort();"

def childCode (t : Trampoline) :=
  let args := (if t.banked then ["frame->banks"] else []) ++ t.fields.map ("frame->" ++ ·.name)
  t.start.render "frame->pair" t.worker args ++ ";"

def trampoline : Parse Trampoline := fun ts => do
  let ts ← consume "typedef struct {" ts
  let (banked,ts) := optionalText "struct vive_row *const *banks;" ts
  let (fields,ts) ← fields (.length ts) 0 ts
  let (channel,ts) := optionalText "struct vive_channel_observation channel;" ts
  let (pair,ts) := optionalText "struct vive_bank_pair pair;" ts
  let .name frame :: .symbol ";" :: ts ← consume "bool ok; }" ts | none
  guard (frame.endsWith "_frame")
  let name := frame.dropRight "_frame".length
  let ts ← consume (entryCode name frame) ts
  let ts ← if channel then consume "vive_channel_local = frame->channel;" ts else some ts
  let ts ← consume "frame->ok =" ts
  let ((entry,target),_) ← start "frame->pair" ts
  guard (pair == (entry != .direct))
  let t := Trampoline.mk name target banked fields channel pair entry
  let ts ← consume (childCode t) ts
  let ts ← if channel then consume "frame->channel = vive_channel_local;" ts else some ts
  let rest ← consume "return NULL; }" ts
  return (t,rest)

private def children : Fuel → Parse (List Trampoline)
  | .done,ts => some ([],ts)
  | .more next,ts => do
    unless ts.head? == some (.name "typedef") do return ([],ts)
    let (child,ts) ← trampoline ts
    let (others,rest) ← children (next ()) ts
    return (child::others,rest)

def trampolines : Parse (List Trampoline) := fun ts => children (.length ts) ts

end Vive.C.Service.Body.Parser
