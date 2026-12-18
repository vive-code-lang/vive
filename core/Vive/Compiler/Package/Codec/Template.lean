-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Source
import Vive.Surface.Frame.Family.Collection
import Vive.Surface.Frame.Family.Private

/-! A package stores the definition header, source rows and lexical
    context of each Surface template for expansion by its clients. -/
namespace Vive.Compiler.Package
open Lean
open scoped TreeCodec

private instance : ToJson (Std.HashSet String) where
  toJson s := toJson s.toList
private instance : FromJson (Std.HashSet String) where
  fromJson? j := Std.HashSet.ofList <$> fromJson? j
deriving instance ToJson, FromJson for Surface.ColumnName

deriving instance ToJson, FromJson for Surface.Frame.LocalMark, Surface.SourcePart, Surface.Site,
  Surface.Frame.IndexSite, Surface.Frame.WorkerRead, Surface.Frame.CellRole, Surface.Frame.CellSite,
  Surface.RangeStep, Surface.TokenRole, Surface.Token, Surface.Expr, Surface.Frame.PlaceNames, Surface.Frame.PlaceBinding,
  Surface.Frame.Logical.Parameter

private instance : ToJson Surface.Frame.PublishedInputs where
  toJson ps := toJson ps.val

private instance : FromJson Surface.Frame.PublishedInputs where
  fromJson? j := do Surface.Frame.PublishedInputs.check (← fromJson? j)

private instance [ToJson α] : ToJson (Std.HashMap String α) where
  toJson s := toJson s.toList
private instance [FromJson α] : FromJson (Std.HashMap String α) where
  fromJson? j := Std.HashMap.ofList <$> fromJson? j

deriving instance ToJson, FromJson for Surface.Frame.HeaderRoles, Surface.Frame.Logical.SignatureTemplate,
  Surface.Frame.CapturedSignature, Surface.Frame.TemplateSource

def decodeImage? [FromJson α] (json : Json) : Except String α :=
  (fromJson? json).mapError fun cause =>
    s!"Cannot decode the compiled package. Repack it from source with `vive package pack DIR -o NAME.vpkg` or obtain an archive built with this compiler.\n{cause}"

instance : ToJson Surface.Frame.DeclarationFamily := ⟨fun f => toJson f.toTemplateSource⟩

instance : FromJson Surface.Frame.DeclarationFamily where
  fromJson? json := do
    let src ← decodeImage? (α := Surface.Frame.TemplateSource) json
    Surface.Frame.Collection.restore src

end Vive.Compiler.Package
