-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Archive.Header
import Vive.Surface.Package.Resolve
import ViveProofs.Json.Decode

/-! Serialization preserves each nominal type reference and
    its spelling. The decoder recreates tokens at the archive
    position, including both payload names in a Result. -/

namespace ViveProofs.Inference.Package.Implementation.Transfer

open Vive.Surface Vive.Surface.Package

open Lean (toJson)
open ViveProofs.Json (field?)

def token (t : Token) := textToken t.text

@[simp] theorem token_text : (token t).text = t.text := rfl

def restored : TypeRef → TypeRef
  | .named t => .named (token t)
  | .host t => .host (token t)
  | .result a b => .result (token a) (token b)

theorem spelling (ty : TypeRef) : (restored ty).spelling = ty.spelling := by cases ty <;> rfl

theorem resolved (s : Scope) (m : Interface) (ty : TypeRef) (mode : ParamMode) :
    s.resolveTy m (restored ty) mode = s.resolveTy m ty mode := by cases ty <;> rfl

theorem type_transfer (ty : TypeRef) : typeFromJson (typeToJson ty) = .ok (restored ty) := by cases ty <;> rfl

def parent (j : Lean.Json) (name : String) :=
  (j.getObjVal? "origins").toOption.bind fun xs => (xs.getObjValAs? String name).toOption

def decoded (p : ParamDecl) (origin : Option String) : ParamDecl :=
  {name := token p.name, mode := p.mode, type := some (restored p.type.get!), origin := origin.map textToken}

def copy (p : ParamDecl) := decoded p (p.origin.map Token.text)

private theorem triple (j : Lean.Json) (n : String) (mode : ParamMode) (ty : TypeRef) :
    memberParam j (.arr #[.str n,.str mode.spelling,typeToJson ty]) =
      .ok {name := textToken n, mode, type := some (restored ty), origin := (parent j n).map textToken} := by
  cases mode <;> cases ty <;> rfl

theorem raw_parameter (p : ParamDecl) (j : Lean.Json) :
    memberParam j (paramToJson p) = .ok (decoded p (parent j p.name.text)) :=
  triple j p.name.text p.mode p.type.get!

theorem read_parameter (h : parent doc p.name.text = p.origin.map Token.text) :
    memberParam doc (paramToJson p) = .ok (copy p) := by rw [raw_parameter,h]; rfl

end ViveProofs.Inference.Package.Implementation.Transfer
