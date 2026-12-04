-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Immediate
import ViveProofs.CoreSyntax.Composition.Assembly
import ViveProofs.CoreSyntax.Composition.Templates
import ViveProofs.CoreSyntax.Composition.Template.Assembly
import ViveProofs.CoreSyntax.Composition.Table
import ViveProofs.CoreSyntax.Composition.Procedure
import ViveProofs.CoreSyntax.Composition.SurfaceRegion.Block

/-! Standalone Core headers and blocks, and Surface declaration
    templates carrying physical rows. -/
namespace ViveProofs.CoreSyntax.Composition
open Grammar (Closed Rules)
open Ebnf (Reference)
open Vive.Core (TypeScope)

inductive Stage where | original | prepared

structure Context where
  types : TypeScope := {}
  stage : Stage := .original

def Body (sg cg : Rules) (path hd : String) (rest : List String) : Stage → Prop
  | .original => Assembly cg (Item sg cg path) hd rest ∨ Fragment sg cg path hd rest ∨
      Static sg cg path hd rest ∨ NamedAssembly.Source sg cg path hd rest
  | .prepared => Assembly cg (Member cg) hd rest

def body (c : Closed sg) (r : Reference md) (path hd rest) (stage) :
    Decidable (Body sg r.rules path hd rest stage) :=
  match stage with
  | .prepared => assembly r (Member r.rules) hd rest
  | .original =>
    letI := mixedAssembly c r path hd rest
    letI := fragment c r.rules path hd rest
    letI := static_ c r.rules path hd rest
    letI := NamedAssembly.source c r path hd rest
    inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

def Physical (sg cg : Rules) (ctx : Context) (path hd : String) (rest : List String) :=
  hd.trimLeft = hd ∧ ((rest = [] ∧ OneLine cg ctx.types path hd) ∨ FrameBlock cg (hd::rest) ∨
    TableBlock cg hd rest ∨ ProcedureBlock cg hd rest ∨
    SurfaceRegion.Block sg path hd rest ∨ Body sg cg path hd rest ctx.stage)

def physical (c : Closed sg) (r : Reference md) (ctx : Context) (path hd rest) :
    Decidable (Physical sg r.rules ctx path hd rest) :=
  letI := oneLine r ctx.types path hd
  letI := SurfaceRegion.block c path hd rest
  letI := body c r path hd rest ctx.stage
  inferInstanceAs (Decidable (_ ∧ ((_ ∧ _) ∨ _ ∨ _ ∨ _ ∨ _ ∨ _)))

end ViveProofs.CoreSyntax.Composition
