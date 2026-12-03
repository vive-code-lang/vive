-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.File
import ViveProofs.CoreSyntax.Composition.Prepared

/-! The optional paired grammar query reads its two references from
    VIVE_CENSUS_COMPOSITION_DIR for a captured standalone source.
    Source text and imported families come from the captured input. -/
namespace Census
open Vive.JsonOutput (Value encode object)
open Vive.Surface.Frame (DeclarationFamilies)
open Vive.Source (FrameSource)
open ViveProofs.CoreSyntax.Composition

private def category (ref : Reference s c) (path : String) (stage : Stage) (p : Part) : String :=
  if admits ref.closed ref.storage {stage} path p then
    match words false p.head with
    | "private"::k::_ | k::_ => k
    | [] => "storage"
  else if Trivia path p.text then "trivia"
  else "logical"

private def counts (ref : Reference s c) (path text : String) (stage : Stage) : Value :=
  let tags := (partition (rows text)).map (category ref path stage)
  object (tags.eraseDups.map (fun tag => (tag,encode (tags.count tag))))

private def failed (msg : String) := object [("status",encode "unrecognized"),("reason",encode msg)]

private def preparation (ref : Reference s c) (path text : String) (deps : DeclarationFamilies) (cache : Option FrameSource) :=
  match ref.prepare path text deps with
  | .error why => failed why
  | .ok p =>
    let labels := match p.certificate with
      | .surface _ => [("status",encode "surface")]
      | .composed _ => [("status",encode "composed"),("parts",counts ref path (generated text p.out) .prepared)]
    let facts := [("rewritten",encode p.out.isSome),
      ("theorem",encode "ViveProofs.CoreSyntax.Composition.Reference.prepare_iff")]
    let observed := match cache with
      | none => []
      | some f => [("matchesCapturedText",encode (p.out.map Vive.Surface.Frame.Expansion.source == f.expansion.map Vive.Surface.Frame.Expansion.source))]
    object (labels ++ facts ++ observed)

private def conclusion (ref : Reference s c) (path text : String) (deps : DeclarationFamilies) (cache : Option FrameSource) :=
  match ref.read path text with
  | .error why => failed why
  | .ok (.surface _) => object [("status",encode "surface"),("theorem",encode "ViveProofs.Grammar.recognize_iff")]
  | .ok (.composed _) =>
    object [("status",encode "composed"),("theorem",encode "ViveProofs.CoreSyntax.Composition.document_iff"),
      ("parts",counts ref path text .original),("prepared",preparation ref path text deps cache)]

def composition (input : Vive.Compiler.Coverage.FileInput) : IO (List (String × Value)) := do
  let some folder ← IO.getEnv "VIVE_CENSUS_COMPOSITION_DIR" | return []
  let root := System.FilePath.mk folder
  let surface ← IO.FS.readFile (root / "surface/spec/grammar.ebnf")
  let core ← IO.FS.readFile (root / "core/spec/SPEC.md")
  match link surface core with
  | .error why => return [("composition",object [("status",encode "invalid edition"),("reason",encode why)])]
  | .ok refs =>
    let path := input.root
    let claim ← match input.evidence with
      | .standalone (some files) => do
        let some text := files.sourceTexts.lookup path | throw (IO.userError s!"missing source at {path}")
        let deps := (files.frameImports[path]?.map (·.families)).getD {}
        pure (conclusion refs path text deps files.preparedFrames[path]?)
      | .client _ => pure (conclusion refs path (← IO.FS.readFile path) {} none)
      | _ => throw (IO.userError "expected source files or a client catalog")
    return [("composition",claim)]

end Census
