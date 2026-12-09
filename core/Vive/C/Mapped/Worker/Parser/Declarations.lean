-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Products

namespace Vive.C.Mapped.Body.Parser
open Scalar (Tokens)

def recordType : Tokens → Option (String × Tokens)
  | .name "struct" :: .name tag :: rest => do
    guard (Scalar.Lexer.identifier tag)
    return ("struct " ++ tag,rest)
  | .name alias :: rest => do
    guard (Scalar.Lexer.identifier alias)
    return (alias,rest)
  | _ => none

def typeName (types : Products) : Tokens → Option (CType × Tokens)
  | .name "uint64_t" :: rest => some (.word,rest)
  | .name "bool" :: rest => some (.flag,rest)
  | .name "vv_bytes" :: rest => some (.text,rest)
  | .name "vv_buffer" :: rest => some (.vector,rest)
  | .name "vv_owner" :: rest => some (.owner,rest)
  | .name "vv_slice" :: rest => some (.sequence,rest)
  | .name "const" :: rest => do
    let (ty,.symbol "*" :: rest) ← recordType rest | none
    return (.object ty,rest)
  | .name alias :: ts => do return (.product alias (← types.entries.lookup alias),ts)
  | _ => none

def declaration (param : Bool) (ts : Tokens) (types : Products := {}) : Option (Variable × Tokens) := do
  let (ty,rest) ← match param,ts with
    | false,.name "uint32_t" :: rest => some (.lowWord,rest)
    | _,_ => typeName types ts
  let (ptr,rest) := match rest with
    | .symbol "*" :: .name "restrict" :: tail | .symbol "*" :: .name "VV_RESTRICT" :: tail => (true,tail)
    | .symbol "*" :: tail => (true,tail)
    | tail => (false,tail)
  let .name id :: rest := rest | none
  guard ((param || !ptr) && Scalar.Lexer.identifier id)
  return (⟨0,id,ty,ptr⟩,rest)

def localSlot (name : String) := if name.startsWith "s" then (name.drop 1).toNat? else none

private def locals (types : Products) : Nat → Tokens → Vars × Tokens
  | 0,ts => ([],ts)
  | n+1,ts => match declaration false ts types with
    | some (x,.symbol ";" :: rest) =>
      match localSlot x.name with
      | some slot =>
        let (vs,rest) := locals types n rest
        ({x with slot} :: vs,rest)
      | none => ([],ts)
    | _ => ([],ts)

private def signature (types : Products) : Tokens → Option (String × Vars × Tokens)
  | .name "bool" :: ts => do
    let (name,params,rest) ← Scalar.Parser.functionHeadWith (fun ts => declaration true ts types) ts
    return (name,params.zipIdx.map (fun (v,i) => {v with slot := i}),rest)
  | _ => none

def declarations (types : Products) : Scalar.Parser.Declarations Variable :=
  ⟨signature types,fun ts => locals types ts.length ts,Variable.name⟩

def place (ts : Tokens) : Option (Scalar.Place × Tokens) := do
  let (.outer p,rest) ← Scalar.Parser.object {} ts | none
  return (p,rest)

/-- Split an application member lvalue at the record pointer.
The root can itself be a dereferenced worker parameter. -/
def path (vars : Vars) : Scalar.Place → Option (Nat × Path)
  | .deref p => do return (← vars.id? p,[])
  | .field p name => do
    let (i,fields) ← path vars p
    return (i,fields ++ [name])
  | _ => none

def field (vars : Vars) (ts : Tokens) : Option (Nat × Path × Tokens) := do
  let (p,rest) ← place ts
  let (i,fields) ← path vars p
  return (i,fields,rest)

end Vive.C.Mapped.Body.Parser
