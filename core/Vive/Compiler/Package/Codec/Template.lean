-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Source
import Vive.Surface.Frame.Family.Declarations
import Vive.Surface.Frame.Family.Private

/-! A package stores the source rows, parameter bindings and lexical
    context of each Surface template for expansion by its clients. -/
namespace Vive.Compiler.Package
open Lean
open scoped TreeCodec

/-- The body determines which instruction rows are literal. -/
private instance : ToJson (Source.AssemblyText.Literals body) := ⟨fun _ => .null⟩
private instance : FromJson (Source.AssemblyText.Literals body) := ⟨fun _ => .ok ⟨_,rfl⟩⟩

private instance : ToJson Surface.Frame.TemplateFormal where
  toJson f := match f.input with
    | .text => .str f.key
    | .capture ty => .str (f.key ++ ":" ++ ty.elim "expr" Subtype.val)
    | .fallback src => Json.mkObj [("key", .str f.key), ("default", .str src)]

private instance : FromJson Surface.Frame.TemplateFormal where
  fromJson? json := do
    if json matches .obj .. then
      return ⟨← json.getObjValAs? String "key", .fallback (← json.getObjValAs? String "default")⟩
    match (← json.getStr?).splitOn ":" with
    | [key] => return ⟨key,.text⟩
    | [key,ty] =>
      let some input := Surface.Frame.TemplateInput.annotated? ty | throw "invalid fragment input type"
      return ⟨key,input⟩
    | _ => throw "invalid template parameter"

/-- The original string form stands for a braced local. -/
private instance : ToJson Surface.Frame.FragmentLocal where
  toJson key :=
    if String.front key == '{' then .str (Surface.Frame.Family.unbraced key)
    else Json.mkObj [("bare",.str key)]

private instance : FromJson Surface.Frame.FragmentLocal where
  fromJson?
    | .str key => .ok ("{" ++ key ++ "}")
    | j => j.getObjValAs? String "bare"

private instance : ToJson (Std.HashSet String) where
  toJson s := toJson s.toList
private instance : FromJson (Std.HashSet String) where
  fromJson? j := Std.HashSet.ofList <$> fromJson? j
deriving instance ToJson, FromJson for Surface.Site, Surface.ColumnName, Surface.TokenRole, Surface.Token
deriving instance ToJson, FromJson for Surface.Expr, Surface.Stmt
deriving instance ToJson, FromJson for Surface.Frame.PlaceNames, Surface.Frame.PlaceBinding
deriving instance ToJson, FromJson for Surface.Frame.Logical.Parameter

private instance : ToJson Surface.Frame.PublishedInputs where
  toJson ps := toJson ps.val

private instance : FromJson Surface.Frame.PublishedInputs where
  fromJson? j := do Surface.Frame.PublishedInputs.check (← fromJson? j)

deriving instance ToJson, FromJson for Surface.Frame.DeclarationFamily

end Vive.Compiler.Package
