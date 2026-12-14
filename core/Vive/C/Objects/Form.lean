-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier

namespace Vive.C.Objects.Declarations

structure Field where
  type_ : String
  name : String
  deriving DecidableEq, Repr

inductive Form where
  | array (element : String) (count : Nat)
  | record (aligned : Nat) (fields : List Field)
  deriving DecidableEq, Repr

open Identifier in
/-- Header guards share a typedef only for identical C member types,
    names, alignment and array counts. -/
def Form.key (f : Form) (name : String) : String :=
  let head := component name
  match f with
  | .array e n => appendComponent (appendComponent (head ++ component "a") e) (toString n)
  | .record n fs =>
    let header := if n == 1 then head ++ sequence ["r","1"]
      else appendComponent (head ++ component "r") (toString n)
    loop header "" (component "") fs
where
  -- A run of same-typed members needs just one encoded type name.
  loop (out ty code : String) : List Field → String
    | [] => out
    | f :: fs =>
      let code := if f.type_ == ty then code else component f.type_
      loop (appendComponent (out ++ code) ("n" ++ f.name)) f.type_ code fs

def Form.typedef (f : Form) (name : String) : String :=
  match f with
  | .array e n => "typedef struct { " ++ e ++ s!" data[{n}]; " ++ "} " ++ name ++ ";"
  | .record n fs =>
    let align := if n == 1 then "" else s!"__attribute__((aligned({n}))) "
    let start := "typedef struct " ++ align ++ "{\n"
    let body := if fs.isEmpty then start ++ "  unsigned char unused;\n" else
      fs.foldl (fun out field => out ++ "  " ++ field.type_ ++ " " ++ field.name ++ ";\n") start
    body ++ "} " ++ name ++ ";"

def Form.declaration (f : Form) (name : String) (guarded : Bool) :=
  let decl := f.typedef name
  if guarded then
    let guard_ := "VV_OBJECT_" ++ f.key name
    s!"#ifndef {guard_}\n#define {guard_}\n{decl}\n#endif"
  else decl

end Vive.C.Objects.Declarations
