-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Server.Utils
import Vive.Editor.Inspect
import Vive.Editor.Holes
import Vive.Editor.Diagnostics
import Vive.Surface.Authoring.Syntax

namespace Vive.Editor

open Lean (Json toJson fromJson?)
open Lean.Lsp (Location)
open _root_.System (FilePath)

structure OpenFile where
  uri : String
  version : Nat
  index : Index
  previous : Option Index := none
  diagnostic : Option (String × Json) := none
  deriving Inhabited

structure Server where
  docs : Std.HashMap String OpenFile := {}
  published : Std.HashMap String (Array Json) := {}
  provider : Option FilePath := none
  project : Option Project := none

def Server.findDoc (s : Server) (uri : String) : Except String OpenFile := do
  let some (_,file) := s.docs.toList.find? (·.2.uri == uri) | throw s!"document is not open: {uri}"
  return file

def Server.texts (s : Server) := s.docs.map fun _ item => item.index.doc.map.source

def Server.publication (s : Server) (uri : String) (diagnostics : Array Json) : Json :=
  Json.mkObj <| [("uri",toJson uri),("diagnostics",toJson diagnostics)] ++
    (s.findDoc uri).toOption.toList.map fun f => ("version",toJson f.version)

def validate (doc : Document) (files : Std.HashMap String String) (s : Server) : IO Index := do
  try
    if let some idx := s.project.bind (·.index? doc) then return idx
    if Source.isSurface doc.map.source || Surface.Frame.explicitModule doc.map.source then
      let graph ← Surface.ModuleGraph.load doc.path (some doc.map.source) files
      if graph.frames.isEmpty then return ← surface doc graph s.provider
      return ← physical doc files (some graph)
    return ← physical doc files
  catch e => return {doc,error := some e.toString}

def report (idx : Index) (s : Server) (error : String) : IO (String × Json) := do
  let p := Problem.inFiles (idx.paths ++ s.docs.keys) error
  let path := idx.pathFor p
  if let some doc := s.docs[path]? then return (doc.uri,p.report doc.index.doc)
  -- This diagnostic may belong to an unopened imported file.
  let data ← try Source.readRegularFile path catch _ => pure ByteArray.empty
  let doc := Document.parse path ((String.fromUTF8? data).getD "")
  return (doc.uri,p.report doc)

/-- All open buffers, including unsaved providers, shadow disk. Refresh the
    affected import closures and clear any diagnostics whose last owner closed. -/
def Server.refresh (server : Server) (out : IO.FS.Stream) (changed : Option String) : IO Server := do
  let texts := server.texts
  let project ← server.project.mapM (·.refresh texts changed)
  let mut s := {server with project}
  let mut publish : Std.HashSet String := {}
  for (path,f) in server.docs do
    if changed.all (fun file => path == file || f.index.error.isSome || f.index.files.toList.any (·.2 == file)) then
      let idx ← validate f.index.doc texts s
      let previous := if idx.error.isNone then some idx else f.previous
      let diagnostic ← idx.error.mapM (report idx s)
      s := {s with docs := s.docs.insert path {f with index := idx,previous,diagnostic}}
      publish := publish.insert f.uri
  let mut issues : Std.HashMap String (Array Json) := {}
  for (_,f) in s.docs do
    if let some (uri,problem) := f.diagnostic then
      let prior := issues.getD uri #[]
      unless prior.contains problem do issues := issues.insert uri (prior.push problem)
  let uris := Std.HashSet.ofList (issues.keys ++ s.published.keys ++ publish.toList)
  for uri in uris do
    let diagnostics := issues.getD uri #[]
    if publish.contains uri || s.published.getD uri #[] != diagnostics then
      out.writeLspNotification ⟨"textDocument/publishDiagnostics",s.publication uri diagnostics⟩
  return {s with published := issues}

def Server.notify (s : Server) (out : IO.FS.Stream) (method : String) (params : Json) : IO Server := do
  match method with
  | "textDocument/didOpen" =>
    let arg : Lean.Lsp.DidOpenTextDocumentParams ← IO.ofExcept (fromJson? params)
    let d := arg.textDocument
    let some file := System.Uri.fileUriToPath? d.uri | return s
    let path := (← Surface.ModuleGraph.overlayPath file).toString
    let f := {uri := d.uri,version := d.version,index := {doc := Document.parse path d.text} : OpenFile}
    ({s with docs := s.docs.insert path f} : Server).refresh out (some path)
  | "textDocument/didChange" =>
    let arg : Lean.Lsp.DidChangeTextDocumentParams ← IO.ofExcept (fromJson? params)
    let f ← IO.ofExcept (s.findDoc arg.textDocument.uri)
    let path := f.index.doc.path
    let map := Document.applyChanges arg.contentChanges f.index.doc.map
    let version := arg.textDocument.version?.getD f.version
    let f := {f with version, index := {doc := Document.parse path map.source}}
    ({s with docs := s.docs.insert path f} : Server).refresh out (some path)
  | "textDocument/didClose" =>
    let arg : Lean.Lsp.DidCloseTextDocumentParams ← IO.ofExcept (fromJson? params)
    let f ← IO.ofExcept (s.findDoc arg.textDocument.uri)
    let path := f.index.doc.path
    ({s with docs := s.docs.erase path} : Server).refresh out (some path)
  | "textDocument/didSave" | "workspace/didChangeWatchedFiles" => s.refresh out none
  | _ => return s

private def Server.references (s : Server) (target : Symbol) (includeDecl : Bool) : Json := Id.run do
  let some definition := target.location | return .arr #[]
  let mut found := if includeDecl then #[definition] else #[]
  for (_,f) in s.docs do
    let idx := f.index
    for row in idx.doc.rows do
      for t in row do
        if t.text != target.name then continue
        let some (sym,r) := idx.resolve? (idx.doc.start t) | continue
        let loc : Location := ⟨idx.doc.uri,r⟩
        if sym.location == target.location && loc != definition then found := found.push loc
  return toJson found

def Server.query (s : Server) (method : String) (params : Json) : Except String Json := do
  let doc ← params.getObjValAs? Lean.Lsp.TextDocumentIdentifier "textDocument"
  let f ← s.findDoc doc.uri
  let idx := f.index
  if method == "textDocument/documentSymbol" then return idx.outline
  let p ← params.getObjValAs? Lean.Lsp.Position "position"
  if method == "textDocument/signatureHelp" then return toJson (idx.signatureHelp p f.previous)
  let some (target,range) := idx.resolve? p | return Json.null
  match method with
  | "textDocument/definition" => return toJson target.location
  | "textDocument/references" =>
    let context ← params.getObjVal? "context"
    return s.references target (← context.getObjValAs? Bool "includeDeclaration")
  | _ => return Json.mkObj [("range",toJson range),("contents",Json.mkObj [
      ("kind","plaintext"),("value",toJson target.detail)])]

def Server.versioned (s : Server) (params : Json) : IO (Lean.Lsp.VersionedTextDocumentIdentifier × OpenFile) := do
  let arg ← IO.ofExcept (params.getObjValAs? Lean.Lsp.VersionedTextDocumentIdentifier "textDocument")
  let f ← IO.ofExcept (s.findDoc arg.uri)
  unless arg.version? == some f.version do throw (IO.userError "source version changed")
  return (arg,f)

private def Server.holes (s : Server) (params : Json) : IO Json := do
  let (arg,f) ← s.versioned params
  let fills ← IO.ofExcept <| Surface.Package.jsonPairs ((params.getObjVal? "fills").toOption.getD (Json.mkObj []))
  let pairs ← IO.ofExcept <| fills.mapM fun (name,value) => do return (name,← value.getStr?)
  let result ← Holes.query f.index.doc s.texts s.project pairs
  return result.setObjVal! "textDocument" (toJson arg)

private def Server.completion (s : Server) (params : Json) : IO Json := do
  let doc ← IO.ofExcept (params.getObjValAs? Lean.Lsp.TextDocumentIdentifier "textDocument")
  let f ← IO.ofExcept (s.findDoc doc.uri)
  let pos ← IO.ofExcept (params.getObjValAs? Lean.Lsp.Position "position")
  let d := f.index.doc
  if (d.row (pos.line+1)).any (·.text == "?") then
    let .ok holes := Holes.discover d | return f.index.complete pos f.previous
    if let some h := holes.find? (fun h => h.range.start ≤ pos && pos ≤ h.range.end) then
      let result ← Holes.query d s.texts s.project []
      let rows ← IO.ofExcept (result.getObjValAs? (Array Json) "holes")
      let row := (rows.find? (fun j => Surface.Driver.string? j "name" == some h.name)).get!
      let options ← IO.ofExcept (row.getObjValAs? (Array Json) "completions")
      return .arr <| options.map fun item =>
        let text := (Surface.Driver.string? item "text").get!
        let edit : Lean.Lsp.TextEdit := {range := h.range,newText := text}
        Json.mkObj [("label",toJson text),("textEdit",toJson edit)]
  return f.index.complete pos f.previous

private def Server.inspectSite (s : Server) (params : Json) : IO Json := do
  let (_, f) ← s.versioned params
  if let some e := f.index.error then throw (IO.userError e)
  let name ← IO.ofExcept (params.getObjValAs? String "entry")
  let selector ← match ← IO.ofExcept (params.getObjValAs? (Option Nat) "pc") with
    | some pc => pure (toString pc)
    | none => do
      let pos ← IO.ofExcept (params.getObjValAs? Lean.Lsp.Position "position")
      pure s!"line:{pos.line+1}"
  let trials ← IO.ofExcept (params.getObjValAs? (Option (List String)) "trials")
  let shorten ← IO.ofExcept (params.getObjValAs? (Option Bool) "shorten")
  return toJson (← inspect f.index.doc s.texts s.project name selector (trials.getD []) (shorten.getD false))

/-- Keep text after the replaced block outside any trailing line comment. -/
def Document.replacement (doc : Document) (range : Lean.Lsp.Range) (text : String) (openLine : Bool) : String :=
  if openLine then
    let stop := doc.map.positions[range.end.line + 1]?.getD doc.map.source.endPos
    let rest := doc.map.source.extract (Document.offset doc.map range.end) stop
    if rest.trim.isEmpty then text else text ++ "\n"
  else text

/-- Validate a body replacement in the current editor overlay. The client
    receives a versioned WorkspaceEdit. This request never writes a file. -/
def Server.bodyEdit (s : Server) (params : Json) : IO Json := do
  let (arg, f) ← s.versioned params
  let name ← IO.ofExcept (params.getObjValAs? String "entry")
  let text ← IO.ofExcept (params.getObjValAs? String "text")
  let some range := f.index.bodies[name]? | throw (IO.userError s!"no editable body for '{name}'")
  let doc := f.index.doc
  let openLine ← IO.ofExcept (Surface.Authoring.fragmentBoundary doc.path text)
  let text := doc.replacement range text openLine
  let map := Document.applyChange doc.map (.rangeChange range text)
  let files := s.texts.insert doc.path map.source
  let project ← s.project.mapM (·.refresh files (some doc.path))
  let updated ← validate (Document.parse doc.path map.source) files {s with project}
  if let some e := updated.error then throw (IO.userError e)
  let edit : Lean.Lsp.TextEdit := {range,newText := text}
  let change := Json.mkObj [("textDocument",toJson arg),("edits",toJson #[edit])]
  return Json.mkObj [("documentChanges",toJson #[change])]

private def capabilities := Json.mkObj [
  ("positionEncoding","utf-16"),
  ("textDocumentSync",Json.mkObj [("openClose",toJson true),("change",toJson 2),("save",toJson true)]),
  ("signatureHelpProvider",Json.mkObj [("triggerCharacters",toJson #["(",","])]),
  ("definitionProvider",toJson true),("hoverProvider",toJson true),
  ("documentSymbolProvider",toJson true),("referencesProvider",toJson true),
  ("completionProvider",Json.mkObj [("triggerCharacters",toJson #[".","?"])])]

def Server.respond (s : Server) (out : IO.FS.Stream) (id : Lean.JsonRpc.RequestID)
    (method : String) (params : Option Lean.Json.Structured) : IO Unit := do
  match method with
  | "initialize" =>
    out.writeLspMessage (.response id (Json.mkObj [
      ("serverInfo",Json.mkObj [("name","Vive")]),("capabilities",capabilities)]))
  | "vive/holes" =>
    try out.writeLspMessage (.response id (← s.holes (toJson params)))
    catch e => out.writeLspMessage (.responseError id .invalidParams e.toString none)
  | "textDocument/completion" =>
    try out.writeLspMessage (.response id (← s.completion (toJson params)))
    catch e => out.writeLspMessage (.responseError id .invalidParams e.toString none)
  | "vive/inspect" =>
    try out.writeLspMessage (.response id (← s.inspectSite (toJson params)))
    catch e => out.writeLspMessage (.responseError id .invalidParams e.toString none)
  | "vive/checkBodyEdit" =>
    try out.writeLspMessage (.response id (← s.bodyEdit (toJson params)))
    catch e => out.writeLspMessage (.responseError id .invalidParams e.toString none)
  | "shutdown" =>
    out.writeLspMessage (.response id .null)
  | "textDocument/documentSymbol" | "textDocument/definition" | "textDocument/hover"
  | "textDocument/references" | "textDocument/signatureHelp" =>
    match s.query method (toJson params) with
    | .ok value => out.writeLspMessage (.response id value)
    | .error e => out.writeLspMessage (.responseError id .invalidParams e none)
  | _ => out.writeLspMessage (.responseError id .methodNotFound method none)

inductive Turn where
  | exit (code : UInt32)
  | next (server : Server) (shutdown : Bool)

def Server.dispatch (s : Server) (out : IO.FS.Stream) (shutdown : Bool) (msg : Lean.JsonRpc.Message) : IO Turn := do
  match msg with
  | .notification "exit" _ => return .exit (if shutdown then 0 else 1)
  | .notification method params =>
    try return .next (← s.notify out method (toJson params)) shutdown
    catch e =>
      IO.eprintln e
      return .next s shutdown
  | .request id method params =>
    s.respond out id method params
    return .next s (shutdown || method == "shutdown")
  | _ => return .next s shutdown

open scoped Vive.Analysis.IOOrder in
def listen (input out : IO.FS.Stream) (s : Server) (shutdown : Bool) : IO UInt32 := do
  match ← s.dispatch out shutdown (← input.readLspMessage) with
  | .exit code => return code
  | .next s shutdown => listen input out s shutdown
partial_fixpoint

def serve (provider : Option FilePath := none) (project : Option Project := none) : IO UInt32 := do
  let input ← IO.getStdin
  let out ← IO.getStdout
  listen input out {provider,project} false

end Vive.Editor
