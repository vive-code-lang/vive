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
  let (_,ts) := optionalText "const" ts
  let .name ty :: tail := ts | none
  let kind ← match ty with
    | "uint64_t" => some CType.word
    | "vv_owner" => some .owner
    | _ => none
  let (pointer,tail) := optionalText "*" tail
  let name := "s" ++ toString index
  let rest ← consume (name ++ ";") tail
  return (⟨index,name,kind,pointer⟩,rest)

private def fields : Nat → Nat → Parse (List Variable)
  | 0,_,ts => some ([],ts)
  | fuel+1,i,ts => do
    let some (v,ts) := field i ts | return ([],ts)
    let (vs,rest) ← fields fuel (i+1) ts
    return (v::vs,rest)

/-- Read the callee and the range claim before its regular arguments.
    The comma-expression form still has a closing parenthesis to read. -/
def start (pair : String) : Parse (Start × String) := fun ts => do
  let claim := "vive_pair_first(&" ++ pair ++ ")"
  let (pre,ts) := optionalText ("(" ++ claim ++ ",") ts
  let .name symbol :: .symbol "(" :: ts := ts | none
  guard (symbol.startsWith "vv_p_")
  if let some target := reservedName? symbol then
    guard (!pre)
    let ts ← consume claim ts
    let (offset,ts) := match ts with
      | .symbol "+" :: .number i :: rest => (some i,rest)
      | _ => (none,ts)
    return ((.reserved offset,target),← consume "," ts)
  return ((if pre then .claim else .direct,symbol),ts)

def trampoline : Parse Trampoline := fun ts => do
  let ts ← consume "typedef struct {" ts
  let (banked,ts) := optionalText "struct vive_row *const *banks;" ts
  let (fields,ts) ← fields ts.length 0 ts
  let (channel,ts) := optionalText "struct vive_channel_observation channel;" ts
  let (pair,ts) := optionalText "struct vive_bank_pair pair;" ts
  let .name frame :: .symbol ";" :: ts ← consume "bool ok; }" ts | none
  guard (frame.endsWith "_frame")
  let name := frame.dropRight "_frame".length
  let prefix_ := "static void *" ++ name ++ "(void *arg) { " ++ frame ++ " *frame = arg; " ++
    "if (pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, NULL)) abort();"
  let ts ← consume prefix_ ts
  let ts ← if channel then consume "vive_channel_local = frame->channel;" ts else some ts
  let ts ← consume "frame->ok =" ts
  let ((entry,target),_) ← start "frame->pair" ts
  guard (pair == (entry != .direct))
  let args := (if banked then ["frame->banks"] else []) ++ fields.map ("frame->" ++ ·.name)
  let ts ← consume (entry.render "frame->pair" target args ++ ";") ts
  let ts ← if channel then consume "frame->channel = vive_channel_local;" ts else some ts
  let rest ← consume "return NULL; }" ts
  return (⟨name,target,banked,fields,channel,pair,entry⟩,rest)

def trampolines : Nat → Parse (List Trampoline)
  | 0,ts => some ([],ts)
  | fuel+1,ts => do
    unless ts.head? == some (.name "typedef") do return ([],ts)
    let (child,ts) ← trampoline ts
    let (others,rest) ← trampolines fuel ts
    return (child::others,rest)

end Vive.C.Service.Body.Parser
