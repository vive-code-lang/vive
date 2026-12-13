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

private instance : ToJson {s : String // Surface.validName s} where
  toJson ty := .str ty.val

private instance : FromJson {s : String // Surface.validName s} where
  fromJson? json := do
    let ty ← json.getStr?
    if h : Surface.validName ty then return ⟨ty,h⟩
    throw "invalid fragment input type"

deriving instance ToJson, FromJson for Surface.Frame.TemplateBinding, Surface.Frame.TemplateInput, Surface.Frame.TemplateFormal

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
