-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Templates
import Vive.C.Storage.Parser.Block
import Vive.C.Storage.Cleanup

/-!
Read the calls and traversals in generated finalizers. A loop calls
its child on the exact typed subscript of the enclosing collection.
The sparse loop tests occupancy before disposing each child.
-/
namespace Vive.C.Service.Body.Parser.Cleanup
open Vive.C.Storage (Ty Term Visit Destructor Catalog)
open Scalar (Tokens)

private def object : Term := .deref (.name "p")

private def path : Term → Option (List String)
  | .deref (.name "p") => some []
  | .field x id => do return (← path x) ++ [id]
  | _ => none

private def call : Parse (String × Term) := fun ts => do
  let (.discard (.invoke name (.cons x .nil)),rest) ← Storage.Parser.action ts | none
  return ((name,x),rest)

private def direct : Parse Storage.Cleanup := fun ts => do
  let ((name,arg),rest) ← call ts
  let fields ← match arg with
    | .name "p" => some []
    | .address x => path x
    | _ => none
  return (⟨name,.field fields⟩,rest)

private def visit (base index : Term) (how : Ty → Visit) : Parse Storage.Cleanup := fun ts => do
  let ((name,.address (.index (.cast (.ptr ty false) src) idx)),rest) ← call ts | none
  guard (src == .field base "data" && idx == index)
  return (⟨name,how ty⟩,← consume "}" rest)

private def loop : Parse Storage.Cleanup := fun ts => do
  if let some (.number n :: rs) := consume "for (size_t i =" ts then
    let ((name,.address (.index src idx)),tail) ← call (← consume "; i-- > 0;) {" rs) | none
    guard (src == .field object "data" && idx == .name "i")
    return (⟨name,.array n⟩,← consume "}" tail)
  if let some ts := consume "while (p->len) {" ts then
    return ← visit object (.bump (.field object "len") false false) .dense ts
  let i := Term.name "i"
  if let some ts := consume "if (p->len) { for (size_t i = p->cap; i-- > 0;) if (p->used[i]) {" ts then
    let (op,rest) ← visit object i .sparse ts
    return (op,← consume "}" rest)
  let storage := Term.field object "storage"
  if let some ts := consume "for (size_t i = p->storage.len; i-- > p->read;) {" ts then
    return ← visit storage i .unread ts
  visit storage i .kept (← consume "for (size_t i = p->kept; i-- > 0;) {" ts)

private def body : Nat → Parse (List Storage.Cleanup)
  | _,.symbol "}" :: rest => some ([],rest)
  | n+1,ts => do
    let (x,ts) ← direct ts <|> loop ts
    let (xs,rest) ← body n ts
    return (x::xs,rest)
  | 0,_ => none

def destructor : Parse Destructor := fun ts => do
  let .name name :: .symbol "(" :: ts ← consume "static inline void" ts | none
  guard (name.startsWith "vv_drop_" || name.startsWith "drop_")
  let (.ptr ty false,ts) ← Storage.Parser.ctype ts | none
  let rest ← consume "p) {" ts
  let (actions,tail) ← body rest.length rest
  return (⟨name,ty,actions⟩,tail)

/-- Skip a complete top-level C declaration or function. -/
def skip (level : Nat) : Tokens → Tokens
  | [] => []
  | .symbol ";" :: ts => if level == 0 then ts else skip level ts
  | .symbol "{" :: ts => skip (level+1) ts
  | .symbol "}" :: ts => if level ≤ 1 then ts else skip (level-1) ts
  | _ :: ts => skip level ts

private def more : Nat → Catalog → Tokens → Catalog
  | 0,c,_ | _,c,[] => c
  | n+1,c,ts =>
    if let some (d,rest) := destructor ts then more n {c with cleanup := d::c.cleanup} rest
    else more n c (skip 0 ts)

def declarations (seen : Catalog) (ts : Tokens) : Catalog :=
  let (types,rest) := Storage.Parser.group ts.length seen.types ts
  more rest.length {seen with types} rest

end Vive.C.Service.Body.Parser.Cleanup
