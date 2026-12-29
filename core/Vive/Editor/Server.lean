-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Lsp.Communication
import Vive.Editor.Inspect
import Vive.Editor.Holes
import Vive.Editor.Diagnostics
import Vive.Surface.Authoring.Syntax

namespace Vive.Editor

open Lean (Json toJson fromJson?)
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
  library? : Option FilePath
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
    return ← physical doc files s.library?
  catch e => return {doc,error := some e.toString}

/-- A packed header can have an address without a document. Keep its
    source metadata but only publish navigable links for real snapshots. -/
def Problem.links (p : Problem) (idx : Index) (s : Server) : List Json :=
  p.related.filterMap fun note => do
    let captured := idx.diagnosticDocs[note.source]? <|> s.project.bind fun project =>
      project.images.values.findSome? fun image => image.toOption.bind (·.docs[note.source]?)
    let path := captured.elim note.source (·.path)
    let (uri,doc) ← match s.docs[path]? with
      | some f => some (f.uri,f.index.doc)
      | none => captured.map fun doc => (doc.uri,doc)
    let location : Lean.Lsp.Location := ⟨uri,doc.rowRange note.line⟩
    return Json.mkObj [("location",toJson location),("message",toJson note.message)]

def report (idx : Index) (s : Server) (error : String) : IO (String × Json) := do
  let p := Problem.inFiles (idx.paths ++ s.docs.keys) error
  let path := idx.pathFor p
  if let some doc := s.docs[path]? then return (doc.uri,p.report doc.index.doc (p.links idx s))
  -- This diagnostic may belong to an unopened imported file.
  let data ← try Source.readRegularFile path catch _ => pure ByteArray.empty
  let doc := Document.parse path ((String.fromUTF8? data).getD "")
  return (doc.uri,p.report doc (p.links idx s))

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
    let f := {f with version, index := {doc := Document.ofMap path map}}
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
  for (_,f) in s.docs do found := found ++ f.index.references target definition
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
      ("kind","plaintext"),("value",toJson (target.detail ++ target.lenderNote?.elim "" ("\n" ++ ·)))])]

def Server.versioned (s : Server) (params : Json) : IO (Lean.Lsp.VersionedTextDocumentIdentifier × OpenFile) := do
  let arg ← IO.ofExcept (params.getObjValAs? Lean.Lsp.VersionedTextDocumentIdentifier "textDocument")
  let f ← IO.ofExcept (s.findDoc arg.uri)
  unless arg.version? == some f.version do throw (IO.userError "source version changed")
  return (arg,f)

private def Server.holeSources (s : Server) : Holes.Sources :=
  ⟨s.texts,s.project,s.library?⟩

private def Server.holes (s : Server) (params : Json) : IO Json := do
  let (arg,f) ← s.versioned params
  let fills ← IO.ofExcept <| Surface.Package.jsonPairs ((params.getObjVal? "fills").toOption.getD (Json.mkObj []))
  let pairs ← IO.ofExcept <| fills.mapM fun (name,value) => do return (name,← value.getStr?)
  let result ← Holes.query f.index.doc s.holeSources pairs
  return result.setObjVal! "textDocument" (toJson arg)

private def Server.completion (s : Server) (params : Json) : IO Json := do
  let doc ← IO.ofExcept (params.getObjValAs? Lean.Lsp.TextDocumentIdentifier "textDocument")
  let f ← IO.ofExcept (s.findDoc doc.uri)
  let pos ← IO.ofExcept (params.getObjValAs? Lean.Lsp.Position "position")
  let d := f.index.doc
  if let some (holes,h) := Holes.completionSite? d pos then
    return ← Holes.completion d s.holeSources holes h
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
  return toJson (← inspect f.index.doc s.texts s.project name selector
    (trials.getD []) (shorten.getD false) s.library?)

/-- Check the new buffer with the same providers as the open document.
    The client receives an edit against this exact version. -/
private def Server.checkedEdit (s : Server) (arg : Lean.Lsp.VersionedTextDocumentIdentifier)
    (doc : Document) (edit : Lean.Lsp.TextEdit) (report : Except String Json → IO α) : IO α := do
  let map := Document.applyChange doc.map (.rangeChange edit.range edit.newText)
  let files := s.texts.insert doc.path map.source
  let project ← s.project.mapM (·.refresh files (some doc.path))
  let updated ← validate (Document.ofMap doc.path map) files {s with project}
  if let some e := updated.error then return ← report (.error e)
  let change := Json.mkObj [("textDocument",toJson arg),("edits",toJson #[edit])]
  report (.ok (Json.mkObj [("documentChanges",toJson #[change])]))

def Server.bodyEdit (s : Server) (params : Json) : IO Json := do
  let (arg,f) ← s.versioned params
  let name ← IO.ofExcept (params.getObjValAs? String "entry")
  let text ← IO.ofExcept (params.getObjValAs? String "text")
  let some range := f.index.bodies[name]? | throw (IO.userError s!"no editable body for '{name}'")
  IO.ofExcept (Surface.Authoring.fragment f.index.doc.path text)
  s.checkedEdit arg f.index.doc {range,newText := text} IO.ofExcept

/-- Try only input markers at the compiler's current call diagnostic.
    Never infer a grant from client diagnostics or change a declaration. -/
private def Server.callFix (s : Server) (params : Json) : IO Json := do
  let arg ← IO.ofExcept (params.getObjValAs? Lean.Lsp.TextDocumentIdentifier "textDocument")
  let f ← IO.ofExcept (s.findDoc arg.uri)
  let range ← IO.ofExcept (params.getObjValAs? Lean.Lsp.Range "range")
  let context ← IO.ofExcept (params.getObjVal? "context")
  let kinds ← IO.ofExcept (context.getObjValAs? (Option (Array String)) "only")
  let empty := Json.arr #[]
  if kinds.any (fun xs => !xs.contains "quickfix" && !xs.contains "") then return empty
  let some (uri,issue) := f.diagnostic | return empty
  unless uri == f.uri && (issue.getObjValAs? String "code").toOption == some "S_CALL" do return empty
  let site ← IO.ofExcept (issue.getObjValAs? Lean.Lsp.Range "range")
  unless contains site range.start || contains range site.start do return empty
  let doc := f.index.doc
  let map := doc.map
  let stop := Document.offset map site.end
  let token := map.source.extract (Document.offset map site.start) stop
  -- A place can be named `edit`. Its next token may be on another line.
  let marked := Surface.transferWord token && Id.run do
    for i in [site.end.line:doc.rows.size] do
      if let some next := doc.rows[i]!.find? (fun t => site.end ≤ doc.start t) then
        return Surface.transferOperand next.text
    return false
  let current := if marked then token else ""
  for mode in ["edit","move",""] do
    if mode == current then continue
    let finish := if !marked then site.start
      else if mode.isEmpty && map.source.get stop == ' ' then map.position (map.source.next stop)
      else site.end
    let newText := if marked then mode else mode ++ " "
    let replacement : Lean.Lsp.TextEdit := {range := ⟨site.start,finish⟩,newText}
    let .ok edit ← s.checkedEdit ⟨uri,some f.version⟩ doc replacement pure | continue
    let title := if mode.isEmpty then s!"Remove '{token}' from this argument" else s!"Pass this input with '{mode}'"
    return .arr #[Json.mkObj [("title",toJson title),("kind","quickfix"),("diagnostics",.arr #[issue]),("edit",edit)]]
  return empty

private def capabilities := Json.mkObj [
  ("positionEncoding","utf-16"),
  ("textDocumentSync",Json.mkObj [("openClose",toJson true),("change",toJson 2),("save",toJson true)]),
  ("signatureHelpProvider",Json.mkObj [("triggerCharacters",toJson #["(",","])]),
  ("definitionProvider",toJson true),("hoverProvider",toJson true),
  ("documentSymbolProvider",toJson true),("referencesProvider",toJson true),
  ("codeActionProvider",Json.mkObj [("codeActionKinds",toJson #["quickfix"])]),
  ("completionProvider",Json.mkObj [("triggerCharacters",toJson #[".","?"])])]

def Server.respond (s : Server) (out : IO.FS.Stream) (id : Lean.JsonRpc.RequestID)
    (method : String) (params : Option Lean.Json.Structured) : IO Unit := do
  let reply := fun (query : IO Json) => do
    try out.writeLspMessage (.response id (← query))
    catch e => out.writeLspMessage (.responseError id .invalidParams e.toString none)
  match method with
  | "initialize" =>
    out.writeLspMessage (.response id (Json.mkObj [
      ("serverInfo",Json.mkObj [("name","Vive")]),("capabilities",capabilities)]))
  | "vive/holes" => reply (s.holes (toJson params))
  | "textDocument/completion" => reply (s.completion (toJson params))
  | "textDocument/codeAction" => reply (s.callFix (toJson params))
  | "vive/inspect" => reply (s.inspectSite (toJson params))
  | "vive/checkBodyEdit" => reply (s.bodyEdit (toJson params))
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

/-- Headers count bytes on the wire, including both halves of an escaped
    surrogate pair. Decode JSON only after consuming the frame body. -/
def readFrame (input : IO.FS.Stream) : IO Lean.JsonRpc.Message := do
  try
    let mut fields := []
    repeat
      let line ← input.getLine
      if line == "\r\n" then break
      if line.isEmpty then throw (IO.userError "Stream was closed")
      match if line.endsWith "\r\n" then (line.dropRight 2).splitOn ": " else [] with
      | name :: value :: rest =>
        fields := (name, ": ".intercalate (value :: rest)) :: fields
      | _ => throw (IO.userError s!"Invalid header field: {repr line}")
    fields := fields.reverse
    let some length := fields.lookup "Content-Length"
      | throw (IO.userError s!"No Content-Length field in header: {fields}")
    let some n := length.toNat?
      | throw (IO.userError s!"Content-Length header field value '{length}' is not a Nat")
    let some body := String.fromUTF8? (← input.read (USize.ofNat n))
      | throw (IO.userError "invalid UTF-8")
    IO.ofExcept (JsonInput.parse body >>= fromJson?)
  catch e =>
    throw (IO.userError s!"Cannot read LSP message: {e}")

open scoped Vive.Analysis.IOOrder in
def listen (input out : IO.FS.Stream) (s : Server) (shutdown : Bool) : IO UInt32 := do
  match ← s.dispatch out shutdown (← readFrame input) with
  | .exit code => return code
  | .next s shutdown => listen input out s shutdown
partial_fixpoint

def serve (provider : Option FilePath := none) (project : Option Project := none) : IO UInt32 := do
  let input ← IO.getStdin
  let out ← IO.getStdout
  listen input out {library? := provider,project} false

def command : List String → IO UInt32
  | "--holes" :: args => Holes.command args
  | [] | ["--stdio"] => serve
  | ["--core-library",path] => serve (some path)
  | "--project" :: dir :: options => do
    let project ← Project.load (dir :: options).toArray
    serve (project := some project)
  | _ => do IO.eprintln "usage: vive lsp [--stdio | --core-library FILE | --project DIR [--feature NAME]...]"; return 2

end Vive.Editor
