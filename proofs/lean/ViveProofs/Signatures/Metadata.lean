-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Signatures.Projection
import ViveProofs.Text.Qualified
import ViveProofs.Text.Trim

namespace ViveProofs.Signatures
open Lean Vive.Surface Vive.Surface.Package Vive.Surface.Driver

/-- Metadata and the two call templates use names visible in the declaration's
    own module. The package import omits the package version. -/
theorem declaration (m : Interface) (n : Token) (ps : Array ParamDecl) (ty : TypeRef)
    (binders effects : Array Token) :
    let row := callableInfo m n ps ty binders effects
    let alias := (m.name.splitOn ".").getLast!
    let pkg := (m.package.splitOn "@").head!
    row.name = qualified m n.text ∧ row.kind = "function" ∧ row.scope = "package" ∧ row.public_ ∧
      row.file = m.origin ∧ row.line = n.line ∧ row.column = n.column ∧
      row.typeParams = binders.toList.map Token.text ∧ row.effects = effects.toList.map Token.text ∧
      row.success = [("result",ty.spelling)] ∧ row.failure = [] ∧ row.frame = none ∧
      row.calls = [("import","import " ++ pkg ++ "." ++ m.name ++ " as " ++ alias ++ ";"),
                   ("expression",alias ++ "." ++ n.text ++ "(" ++
                     String.intercalate ", " (ps.toList.map fun p => p.name.text) ++ ")")] := by
  have package : (m.package.splitOn "@").head! = m.package.takeWhile (· != '@') :=
    (Text.splitOn_head m.package '@').trans (Text.takeWhile ..).symm
  simp [callableInfo,Id.run,SignatureInfo.frame,SignatureInfo.calls,Thunk.get,Interface.qualifiedName,
    String.append_assoc,qualified,Text.short_eq,package]

def access : ParamMode → String
  | .value => "val" | .view => "read" | .edit => "edit" | .take => "take"

def parameter (p : ParamDecl) (t : TypeRef) : SignatureParameter :=
  ⟨p.name.text, t.spelling ++ (p.origin.map ("@" ++ ·.text)).getD "", access p.mode, none⟩

theorem parameter_count : (callableInfo m n params t bs es).parameters.length = params.size := by
  simp [callableInfo, Id.run]

theorem parameter_at {i : Nat} (hit : params[i]? = some p) (typed : p.type = some t) :
    (callableInfo m n params result bs es).parameters[i]? = some (parameter p t) := by
  simp [callableInfo, Id.run, hit, typed, parameter, SignatureParameter.declared, SignatureParameter.declaredWith, SignatureParameter.value]
  cases p.mode <;> rfl

/-- The complete key list for a compact package signature. -/
def keys (row : SignatureInfo) : List String :=
  ["name", "kind", "scope", "public", "declaration", "type_params", "parameters", "success", "failure", "calls"] ++
    if row.effects.isEmpty then [] else ["effects"]

structure Fields (i : SignatureInfo) (kv : List (String × Json)) : Prop where
  names : kv.map Prod.fst = keys i
  name : kv.lookup "name" = some i.name
  origin : kv.lookup "declaration" = some (Json.mkObj [
    ("file",i.file),("line",toJson i.line),("column",toJson i.column)])
  binders : kv.lookup "type_params" = some (toJson i.typeParams)
  params : kv.lookup "parameters" = some (toJson (i.parameters.map fun p =>
    Json.mkObj [("name",p.name),("type",p.type),("mode",p.mode)]))
  success : kv.lookup "success" = some (toJson (i.success.map fun (name,ty) => Json.mkObj [("name",name),("type",ty)]))
  calls : kv.lookup "calls" = some (toJson (i.calls.map fun (form,text) => Json.mkObj [("form",form),("text",text)]))
  effects : kv.lookup "effects" = if i.effects.isEmpty then none else some (toJson i.effects)

theorem Published.compact (h : Published m row) : ∃ kv, row.report = Json.mkObj kv ∧ Fields row kv := by
  obtain ⟨frame,ps,inputs⟩ : row.frame = none ∧ ∃ ps : List ParamDecl,
      row.parameters = ps.map SignatureParameter.declared := by
    cases h with
    | member _ _ eq => cases eq; exact ⟨rfl,_,rfl⟩
    | numeric _ desc => obtain ⟨_,_,_,_,rfl⟩ := desc; exact ⟨rfl,_,rfl⟩
  have params : row.parameters.map SignatureParameter.report = row.parameters.map fun p =>
        Json.mkObj [("name",p.name),("type",p.type),("mode",p.mode)] := by
    rw [inputs, List.map_map, List.map_map]
    rfl
  unfold SignatureInfo.report
  rw [frame, params]
  refine ⟨_,rfl,?_⟩
  cases he : row.effects.isEmpty <;> constructor <;> first | rfl | simp only [keys, he]; rfl

end ViveProofs.Signatures
