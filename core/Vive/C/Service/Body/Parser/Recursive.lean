-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Control
import Vive.C.Service.Body.Parser.Cleanup

/-!
# Recursive destruction in an observed C unit

The generated walker keeps the parent, resume point and next index
in its own local variables and in the descriptors it visits. Read
the emitted C functions with the ordinary structured control reader.
Calls into the generated finalizers are explicitly linked to these
definitions, with parameter conversion and their own continuations.
-/
namespace Vive.C.Service.Body.Parser.Recursive
open Mapped.Body (Vars)
open Scalar (Tokens)
open Storage (Arguments Action Destination Catalog)

private def parameters : Parse Vars := fun ts => do
  if let some rest := consume "size_t start, void *frame)" ts then
    return ([⟨0,"start",.word,false⟩,⟨1,"frame",.object "void *",false⟩],rest)
  let (p,.symbol ")" :: rest) ← Types.variable true ts | none
  guard p.pointer
  return ([p],rest)

private def body (depth : Nat) (acc : Tokens) : Parse Tokens
  | [] => none
  | .symbol "}" :: ts =>
    if depth == 0 then some (acc.reverse,ts) else body (depth-1) (.symbol "}"::acc) ts
  | .symbol "{" :: ts => body (depth+1) (.symbol "{"::acc) ts
  | x::ts => body depth (x::acc) ts

private def function (context : Catalog) : Parse Function := fun ts => do
  let ts ← consume "static inline void" ts <|> consume "static void" ts
  let .name name :: .symbol "(" :: ts := ts | none
  guard ((unscoped name).startsWith "vv_drop_")
  let (params,.symbol "{" :: ts) ← parameters ts | none
  let (ts,rest) ← body 0 [] ts
  let code := ts ++ [.name "return",.symbol ";",.symbol "}"]
  let (proc,tempCount) ← readControl name params [] code (fun _ => none)
  return ({symbol := name,proc,tempCount,signed := false,banked := false,catalog := context},rest)

private def all (context : Catalog) : Nat → Tokens → List Function
  | 0,_ | _,[] => []
  | n+1,ts =>
    if let some (f,rest) := function context ts then f::all context n rest
    else all context n (Cleanup.skip 0 ts)

def helpers (context : Catalog) (ts : Tokens) := all context ts.length ts

private def actuals : Arguments → List Actual
  | .nil => []
  | .cons x xs => .projected x :: actuals xs

private def caller (act : Action) (next : String) : Option Call := do
  let .discard (.invoke name args) := act | none
  guard ((unscoped name).startsWith "vv_drop_")
  return {symbol := name,rows := .none,args := actuals args,yes := next,no := next}

abbrev Labels := List (String × Block)

private def expand (dest : Destination) (label : String) (pre : List Prefix) (seen : List Action) : List Action → Labels
  | [] => [(label,⟨pre,.structured ⟨seen.reverse,dest⟩⟩)]
  | x::xs =>
    let next := label ++ "$next"
    if let some site := caller x next then
      let rest := expand dest next [] [] xs
      if seen.isEmpty then (label,⟨pre,.invoke site⟩) :: rest
      else
        let call := label ++ "$call"
        (label,⟨pre,.structured ⟨seen.reverse,.label call⟩⟩) :: (call,⟨[],.invoke site⟩)::rest
    else expand dest label pre (x::seen) xs

private def calls (line : String × Block) : Labels :=
  match line.2.last with
  | .structured b => expand b.next line.1 line.2.before [] b.actions
  | _ => [line]

def link (f : Function) : Function :=
  {f with proc := {f.proc with blocks := f.proc.blocks.flatMap calls}}

end Vive.C.Service.Body.Parser.Recursive
