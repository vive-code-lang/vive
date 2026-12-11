-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.MemberNames
import Vive.Identifier

namespace Vive.C.Objects.Declarations

/-- Indexed fields retain their original qualified union alias. A named
    field has exactly one storage member in C and C++. -/
inductive Spelling where
  | indexed (label : String)
  | named (label : String)
  deriving DecidableEq, Repr

def Spelling.alias : Spelling → String
  | .indexed label => "field_" ++ label
  | .named label => label

def Spelling.key : Spelling → String
  | .indexed label => "field_" ++ label
  | .named label => "n" ++ label

def Spelling.field (s : Spelling) (i : Nat) :=
  match s with
  | .indexed _ => memberName i
  | .named name => name

structure Field where
  type_ : String
  spelling : Spelling
  deriving DecidableEq, Repr

abbrev Field.alias (f : Field) := f.spelling.alias

def Field.hasName (f : Field) (i : Nat) (name : String) :=
  f.spelling.field i == name || f.alias == name

inductive Form where
  | array (element : String) (count : Nat)
  | record (aligned : Nat) (fields : List Field)
  deriving DecidableEq, Repr

def Form.words : Form → List String
  | .array e n => ["a",e,toString n]
  | .record n fs => "r" :: toString n :: fs.flatMap fun f => [f.type_,f.spelling.key]

/-- Header guards share a typedef only for identical C member types,
    aliases, alignment and array counts. -/
def Form.key (f : Form) (name : String) :=
  Identifier.sequence (name :: f.words)

def Form.typedef (f : Form) (name : String) : String :=
  match f with
  | .array e n => "typedef struct { " ++ e ++ s!" data[{n}]; " ++ "} " ++ name ++ ";"
  | .record n fs =>
    let fields := fs.zipIdx.map fun (f,i) =>
      match f.spelling with
      | .indexed _ => "  union { " ++ f.type_ ++ s!" f{i}; {f.type_} {f.alias}; " ++ "};"
      | .named label => s!"  {f.type_} {label};"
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
