-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Expressions
import Vive.C.Scalar.Function
import Vive.C.Mapped.Worker.Syntax
import Vive.C.Mapped.Worker.Typedefs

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
  let ((id,ptr),rest) ← Scalar.Parser.declarator (if param then .restricted else .valueOnly) rest
  return (⟨0,id,ty,ptr⟩,rest)

def localSlot (name : String) := if name.startsWith "s" then (name.drop 1).toNat? else none

private def localVar (types : Products) : Scalar.TokenReader Variable := fun ts => do
  let (v,rest) ← declaration false ts types
  return ({v with slot := ← localSlot v.name},rest)

private def signature (types : Products) : Tokens → Option (String × Vars × Tokens)
  | .name "bool" :: ts => do
    let (name,params,rest) ← Scalar.Parser.functionHeadWith (fun ts => declaration true ts types) ts
    return (name,params.zipIdx.map (fun (v,i) => {v with slot := i}),rest)
  | _ => none

def declarations (types : Products) : Scalar.Parser.Declarations Variable :=
  ⟨signature types,Scalar.Parser.localDeclsWith (localVar types),Variable.name⟩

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
