-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Source
import Vive.Surface.Frame.Family.Arguments
import Vive.Surface.Frame.Family.Private

/-! A package stores the source rows, parameter bindings and lexical
    context of each Surface template for expansion by its clients. -/
namespace Vive.Compiler.Package
open Lean
open scoped TreeCodec

/-- Reconstruct derived fields from the authored rows and their locations. -/
private instance {α : Type} {value : α} : ToJson {x : α // x = value} := ⟨fun _ => .null⟩
private instance {α : Type} {value : α} : FromJson {x : α // x = value} := ⟨fun _ => .ok ⟨_,rfl⟩⟩

private instance : ToJson (Source.AssemblyText.Literals rows asm) := ⟨fun _ => .null⟩
private instance : FromJson (Source.AssemblyText.Literals rows asm) := ⟨fun _ => .ok ⟨_,rfl⟩⟩

private instance : ToJson Surface.Frame.TemplateType where
  toJson ty := .str ty.val

private instance : FromJson Surface.Frame.TemplateType where
  fromJson? json := do
    let ty ← json.getStr?
    let ts ← Surface.lex "" ty 1
    if let some (field,width) := Surface.Frame.DeclarationFamily.inputType? {path:="",tokens:=ts} then
      if width+1 == ts.size then return field
    throw "invalid fragment input type"

deriving instance ToJson, FromJson for Surface.Frame.TemplateBinding, Surface.Frame.TemplateInput, Surface.Frame.TemplateFormal

private instance : ToJson (Std.HashSet String) where
  toJson s := toJson s.toList
private instance : FromJson (Std.HashSet String) where
  fromJson? j := Std.HashSet.ofList <$> fromJson? j
deriving instance ToJson, FromJson for Surface.Frame.LocalMark
deriving instance ToJson, FromJson for Surface.SourcePart, Surface.Site, Surface.ColumnName, Surface.Frame.CellRole, Surface.Frame.CellSite, Surface.RangeStep, Surface.TokenRole, Surface.Token
deriving instance ToJson, FromJson for Surface.Expr
deriving instance ToJson, FromJson for Surface.Frame.PlaceNames, Surface.Frame.PlaceBinding
deriving instance ToJson, FromJson for Surface.Frame.Logical.Parameter

private instance : ToJson Surface.Frame.PublishedInputs where
  toJson ps := toJson ps.val

private instance : FromJson Surface.Frame.PublishedInputs where
  fromJson? j := do Surface.Frame.PublishedInputs.check (← fromJson? j)

private instance [ToJson α] : ToJson (Std.HashMap String α) where
  toJson s := toJson s.toList
private instance [FromJson α] : FromJson (Std.HashMap String α) where
  fromJson? j := Std.HashMap.ofList <$> fromJson? j

deriving instance ToJson, FromJson for Surface.Frame.HeaderRoles, Surface.Frame.Logical.SignatureTemplate
deriving instance ToJson, FromJson for Surface.Frame.CapturedSignature, Surface.Frame.WorkerCondition, Surface.Frame.WorkerSite, Surface.Frame.FragmentHead, Surface.Frame.FragmentHeads, Surface.Frame.FragmentLocals, Surface.Frame.DeclarationFamily

end Vive.Compiler.Package
