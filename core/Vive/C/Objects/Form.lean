-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier

namespace Vive.C.Objects.Declarations

structure Field where
  type_ : String
  alias : String
  deriving DecidableEq, Repr

inductive Form where
  | array (element : String) (count : Nat)
  | record (aligned : Nat) (fields : List Field)
  deriving DecidableEq, Repr

def Form.words : Form → List String
  | .array e n => ["a",e,toString n]
  | .record n fs => "r" :: toString n :: fs.flatMap fun f => [f.type_,f.alias]

/-- Header guards share a typedef only for identical C member types,
    aliases, alignment and array counts. -/
def Form.key (f : Form) (name : String) :=
  String.join ((name :: f.words).map Identifier.component)

def Form.typedef (f : Form) (name : String) : String :=
  match f with
  | .array e n => "typedef struct { " ++ e ++ s!" data[{n}]; " ++ "} " ++ name ++ ";"
  | .record n fs =>
    let fields := fs.zipIdx.map fun (f,i) =>
      "  union { " ++ f.type_ ++ s!" f{i}; {f.type_} {f.alias}; " ++ "};"
    let align := if n == 1 then "" else s!"__attribute__((aligned({n}))) "
    "typedef struct " ++ align ++ "{\n" ++ String.intercalate "\n"
      (if fields.isEmpty then ["  unsigned char unused;"] else fields) ++ "\n} " ++ name ++ ";"

def Form.declaration (f : Form) (name : String) (guarded : Bool) :=
  let decl := f.typedef name
  if guarded then
    let guard_ := "VV_OBJECT_" ++ f.key name
    String.intercalate "\n" ["#ifndef " ++ guard_, "#define " ++ guard_, decl, "#endif"]
  else decl

end Vive.C.Objects.Declarations
