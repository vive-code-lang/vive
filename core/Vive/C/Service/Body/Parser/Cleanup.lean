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

private def call : Parse (String × Term) := do
  let .discard (.invoke name (.cons x .nil)) ← Storage.Parser.action | failure
  return (name,x)

private def direct : Parse Storage.Cleanup := do
  let (name,arg) ← call
  let fields ← match arg with
    | .name "p" => pure []
    | .address x => do
      let some fields := path x | failure
      pure fields
    | _ => failure
  return ⟨name,.field fields⟩

private def visit (base index : Term) (how : Ty → Visit) : Parse Storage.Cleanup := do
  let (name,.address (.index (.cast (.ptr ty false) src) idx)) ← call | failure
  guard (src == .field base "data" && idx == index)
  Read.skip "}"
  return ⟨name,how ty⟩

private def cleanup : Parse Storage.Cleanup := do
  let i := Term.name "i"
  match (← get).head? with
  | some (.name "while") =>
    Read.skip "while (p->len) {"
    visit object (.bump (.field object "len") false false) .dense
  | some (.name "if") =>
    Read.skip "if (p->len) { for (size_t i = p->cap; i-- > 0;) if (p->used[i]) {"
    visit object i .sparse <* Read.skip "}"
  | some (.name "for") =>
    Read.skip "for (size_t i ="
    if let some n ← optional Read.number then
      let (name,.address (.index src idx)) ← Read.after "; i-- > 0;) {" call | failure
      guard (src == .field object "data" && idx == i)
      Read.skip "}"
      return ⟨name,.array n⟩
    let storage := Term.field object "storage"
    if ← Read.accept "p->storage.len; i-- > p->read;) {" then
      return ← visit storage i .unread
    Read.after "p->kept; i-- > 0;) {" (visit storage i .kept)
  | some (.symbol "}") => failure
  | _ => direct

def finalizerName (name : String) := (unscoped name).startsWith "vv_drop_" || name.startsWith "drop_"

def destructor : Parse Destructor := do
  let name ← Read.after "static inline void" Read.named
  guard (finalizerName name)
  let .ptr ty false ← Read.after "(" Storage.Parser.ctype | failure
  Read.skip "p) {"
  let actions ← Read.many cleanup
  Read.skip "}"
  return ⟨name,ty,actions⟩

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
