-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.File
import ViveProofs.CoreSyntax.Composition.Prepared

/-! The optional paired grammar query reads its two references from
    VIVE_CENSUS_COMPOSITION_DIR for a captured standalone source.
    Source text, families and codes come from the captured input. -/
namespace Census
open Vive.JsonOutput (Value encode object)
open Vive.Source (Files FrameSource)
open ViveProofs.CoreSyntax.Composition

private def category (ref : Reference s c) (path : String) (ctx : Context) (p : Part) : String :=
  if admits ref.closed ref.storage ctx path p then
    match words false p.head with
    | "private"::k::_ | k::_ => k
    | [] => "storage"
  else if Trivia path p.text then "trivia"
  else "logical"

private def counts (ref : Reference s c) (path text : String) (ctx : Context) : Value :=
  let view := (Vive.Source.Comments.inspect text).render text
  let tags := (partition (rows view)).map (category ref path ctx)
  object (tags.eraseDups.map (fun tag => (tag,encode (tags.count tag))))

private def failed (msg : String) := object [("status",encode "unrecognized"),("reason",encode msg)]

private def labels (ref : Reference s c) {path text ctx}
    (cert : Certificate ref path text ctx) : List (String × Value) :=
  match cert with
  | .surface _ => [("status",encode "surface")]
  | .composed _ => [("status",encode "composed"),("parts",counts ref path text ctx)]

private def preparation (ref : Reference s c) (files : Files) (path : String)
    (types : Vive.Core.TypeScope) (cache : Option FrameSource) : Except String Value := do
  let plan ← files.planHeaders [path] {}
  let some input := plan.sources.find? (·.file == path) | throw s!"missing source at {path}"
  let p ← ref.readModule path input.source (plan.templates path) types input.codes
  let facts := [("rewritten",encode p.out.isSome),
    ("theorem",encode "ViveProofs.CoreSyntax.Composition.Reference.readModule_iff")]
  let result := match p.prepared with
    | .program cert => labels ref cert
    | .trivia _ => [("status",encode "trivia")]
  let observed := match cache with
    | none => []
    | some f => [("matchesCapturedText",encode (p.out.map Vive.Surface.Frame.Expansion.source == f.expansion.map Vive.Surface.Frame.Expansion.source))]
  return object (result ++ facts ++ observed)

private def conclusion (ref : Reference s c) (files : Files) (path text : String) :=
  let types := (files.frameImports.getD path {}).calls.typeScope
  match ref.read path text {types} with
  | .error why => failed why
  | .ok cert =>
    let claim := match cert with
      | .surface _ => "ViveProofs.Grammar.recognize_iff"
      | .composed _ => "ViveProofs.CoreSyntax.Composition.document_iff"
    let fields := ("theorem",encode claim) :: labels ref cert
    let cache : Option FrameSource := files.preparedFrames[path]?
    if (cert matches .surface _) && (cache.bind FrameSource.expansion).isNone then object fields
    else
      let prepared := match preparation ref files path types cache with
        | .ok result => result
        | .error why => failed why
      object (("prepared",prepared) :: fields)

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
        pure (conclusion refs files path text)
      | _ => throw (IO.userError "expected a file source")
    return [("composition",claim)]

end Census
