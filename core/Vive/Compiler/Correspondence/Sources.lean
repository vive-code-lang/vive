-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Values
import Vive.Compiler.Correspondence.Control
import Vive.Compiler.Package.Load

namespace Vive.Compiler.Correspondence
open Core

inductive Authored where
  | value (c : Expression.Source)
  | framed (s : Frame.Source)

abbrev Sources := String → Result Authored

/-- `none` denotes a supplied Core definition or archive boundary.
    An error interpreting a retained definition never becomes a Core body. -/
abbrev Catalog := String → Result (Option Authored)

private def missing : Result α := .error "no retained, unambiguous Surface definition for this procedure"

def Catalog.retained (catalog : Catalog) : Sources := fun name => do
  (← catalog name).elim missing pure

/-- Unspellable suffixes disambiguate private Core declarations. A source
    name is bound in its own module before consulting public symbols. -/
private def lexical (p : Checked) (origin : String) (symbol : String → String) (n : String) :=
  let key := symbol n
  let local_ := p.procs.find? fun q =>
    q.decl.origin == origin && Source.Targets.name ((q.decl.name.splitOn "@").head!) == key
  let public_ := fun _ => (p.findProc? key).filter (!·.decl.isPrivate)
  (local_.orElse public_).map (·.decl.name)

private def frameSource (environment : Source.FrameInterface) (unit : Surface.Frame.Pending) (proc : String)
    (types : Surface.Frame.TypeNames) (resolve : String → Option String) : Result Authored := do
  for d in unit.unit.declarations do
    let some f := d.procedure | continue
    let sig ← declaredProc f.name
    if resolve sig.name != some proc then continue
    let some body := unit.bodies[(d.header.number,d.header.column)]? | continue
    return .framed {signature := f.frame,body,types,resolve,params := sig.params,declaration := d,environment}
  missing

private def direct (environment : Source.FrameInterface) (p : Checked) (file proc : String) (captured : Surface.Package.FramedText) :
    Result (Option Authored) := do
  let scope := captured.names
  let resolve := lexical p file scope.symbol
  let lines := captured.text.splitOn "\n"
  for (line,h) in captured.headers do
    let some d := h.declaration.procedure | continue
    let sig ← declaredProc d.name
    if resolve sig.name != some proc then continue
    if h.declaration.words.head? == some "foreign" then return none

    let previous := (lines.take (line-1)).reverse.findSome? fun row => match row.trim with
      | "arithmetic checked" => some Source.WordArithmetic.checked
      | "arithmetic wrapping" => some Source.WordArithmetic.wrapping
      | _ => none
    let rows := (lines.drop line).takeWhile fun row =>
      row.trim.isEmpty || row.front.isWhitespace || row.front == '#'
    let tokens ← h.body file (String.intercalate "\n" rows) (line+1)
    let mut shapes := environment.shapes
    let mut defaults := {}
    let mut qualifier := ""
    for (text,i) in (lines.take (line-1)).zipIdx do
      -- The header inventory exposes public shapes. Earlier private
      -- records are also visible inside the file that defines them.
      if text.startsWith "private " then
        let header : Source.Line := ⟨i+1,Source.lineTokens text.toSubstring,some file,1⟩
        shapes := shapes.add (environment.calls.nominals.declaration {header}).words
      if text.startsWith "places " || text.startsWith "places:" then
        defaults ← Surface.Frame.Logical.placeTypes file (i+1) text defaults
      if text.trimRight == "namespace" then qualifier := ""
      if text.startsWith "namespace " then qualifier := (text.drop 10).trim ++ "_"
    let logical ← h.exits (previous.getD .checked) qualifier
    return some (.framed {signature := d.frame,body := ⟨tokens,logical⟩,types := scope.types,resolve,params := sig.params
                          declaration := h.declaration,environment := {environment with shapes},defaults})
  return none

private abbrev ValueTable := Std.HashMap String Expression.Source
private abbrev ValueSources := String → Option Expression.Source

/-- Derive generated span and task adapters from their owning source, only
    when a queried worker is absent from the authored declaration table. -/
private def adapters (values : ValueTable) : ValueTable := Id.run do
  let mut result := {}
  for (_,c) in values do
    let .ok (_,body) := Values.lower c | continue
    for (d,index) in body.helpers.zipIdx do
      let some key := d.procedure.bind (fun p => c.resolve p.name) | continue
      result := result.insert key {c with adapter? := some index}
  return result

/-- Reuse the source layout planner's exact worker symbols. Several closed
    instances may have the same authored name and source location. -/
private def valueSources (front : Surface.Pipeline) (layouts : Std.HashMap String Surface.ProcedureLayout)
    (resolve : String → Option String) : ValueSources := Id.run do
  let m := front.checked
  let mut names := {}
  for (n,plan) in layouts do
    if let some key := resolve plan.name then names := names.insert n key
  let templates := m.instances
  let mut result : ValueTable := {}
  for f in m.functions do
    unless f.decl.value matches .function {body := .statements _,..} do continue
    let n := f.decl.name.text
    if let some key := names[n]? then
      result := result.insert key {
        types := m.types,fn := f,names,templates,layouts,resolve
        providers := front.providers,operands := front.operandTemps n}
  let extra := Thunk.mk fun _ => adapters result
  return fun n => result[n]?.orElse fun _ => extra.get[n]?

private def moduleSources (files : Source.Files) (p : Checked) (file : String) : Result ValueSources := do
  let some snapshot := files.surfaceCaptures[file]? | missing
  let docs := files.lexicalTexts.insertMany files.texts
  let f ← Surface.Frontend.admit (← Surface.ModuleGraph.restore snapshot docs)
  let scope := files.names.getD file {}
  let (layouts,_) ← f.physical
  return valueSources f.toPipeline layouts (lexical p file scope.symbol)

private def mixedSources (files : Source.Files) (p : Checked) (file : String) : Result ValueSources := do
  let (_,_,front) ← match files.surfaceCaptures[file]? with
    | some c => Source.frameGraph (← Surface.ModuleGraph.restore c (files.lexicalTexts.insertMany files.texts))
    | none =>
      let some text := files.texts.lookup file | missing
      Source.frameWithValues file text (some file)
  let some front := front | missing
  let scope := files.names.getD file {}
  let (_,targets) := Source.valueCalls front.graph
  let (layouts,_) ← front.physical targets
  return valueSources front.toPipeline layouts (lexical p file scope.symbol)

private def environment (shared own : Source.FrameInterface) : Source.FrameInterface :=
  {shared with calls := shared.calls.withLocals own.calls
               shapes := shared.shapes.insertMany own.shapes.toList
               tables := shared.tables.insertMany own.tables.toList}

/-- Restore captured lexical source once per queried module. -/
def fileCatalog (files : Source.Files) (p : Checked) : Catalog :=
  let values := files.surfaceModules.map fun file _ => Thunk.mk fun _ => moduleSources files p file
  let mixed := files.frames.map fun file _ => Thunk.mk fun _ => mixedSources files p file
  fun n => do
    let proc ← p.procedure n
    let origin := proc.decl.origin
    let scope := files.names.getD origin {}
    let resolve := lexical p origin scope.symbol
    if let some module := values[origin]? then
      let some c := (← module.get) n | missing
      return some (.value c)
    let imports := files.frameImports.getD origin {}
    if let some unit := files.frames[origin]? then
      let env := environment imports (← Source.FrameInterface.ofModule unit.unit)
      if let .ok source := frameSource env unit n scope.types resolve then return some source
      let some module := mixed[origin]? | missing
      let some c := (← module.get) n | missing
      return some (.value c)
    if let some prepared := files.preparedFrames[origin]? then
      let some src := files.texts.lookup origin | missing
      return ← direct (environment imports prepared.scope) p origin n (.ofFile src prepared scope)
    return none

def fileSources (files : Source.Files) (p : Checked) : Sources :=
  (fileCatalog files p).retained

/-- Rebuild only the lexical vocabulary. Worker bodies and resolved PCs
    from the linked image are never a source of expression or control syntax. -/
private def vocabulary (units : List Package.Unit) :
    Result (Source.FrameInterface × Std.HashMap String Source.FrameInterface) := do
  let mut shared : Source.FrameInterface := {}
  let mut files := {}
  for u in units do
    for m in u.headers do
      let own ← Source.FrameInterface.ofModule m
      files := files.insert (m.file.getD "") own
      shared := {environment shared own with calls := shared.calls.publish own.calls}
  return ({shared with calls := shared.calls.bindAliases}, files)

private def packageSource (v : Source.FrameInterface × Std.HashMap String Source.FrameInterface) (a : Package.Admitted) (p : Checked) (n : String) : Result (Option Authored) := do
  let some q := p.findProc? n | missing
  let env := environment v.1 (v.2.getD q.decl.origin {})
  if let some captured := a.sources.direct[q.decl.origin]? then
    return ← direct env p q.decl.origin n captured
  let some index := a.sources.index? | return none
  let resolve := lexical p q.decl.origin id
  let checked : Surface.CheckedModule := {types := index.types,functions := index.functions}
  let values := valueSources ⟨#[],checked,index.providers,index.ownership⟩ index.layouts resolve
  if let some c := values n then return some (.value c)
  for file in index.units do
    let some unit := file.framed | continue
    let some info := a.sources.infos.find? (·.disk == file.disk) | continue
    let ctx ← info.names a.sources.scope
    if q.decl.origin != ctx.owner.package ++ "/" ++ file.disk then continue
    let ctx := {ctx with privateNames := a.sources.privateNames.getD file.disk {}}
    let local_ := fun name => do
      let target ← (ctx.resolve ((Surface.Site.atPosition 0 0).token name)).toOption
      resolve target.text
    let calls := a.sources.frameScope ctx v.1.calls env.calls
    return some (← frameSource {env with calls} unit n ctx.typeNames local_)
  return none

def packageCatalog (sources : List Package.Admitted) (p : Checked)
    (units : List Package.Unit := sources.map (·.product.image)) : Catalog :=
  let vocab := Thunk.mk fun _ => vocabulary units
  fun n => do
    let some a := sources.find? (fun unit => unit.product.image.members.any (·.signature.name == n)) | return none
    packageSource (← vocab.get) a p n

def packageSources (sources : List Package.Admitted) (p : Checked)
    (units : List Package.Unit := sources.map (·.product.image)) : Sources :=
  (packageCatalog sources p units).retained

private def word := Surface.Ty.named "(unsigned word)"
private def surfaceType : Ty → Option Surface.Ty
  | .word => some word | .bytes => some (.view .bytes)
  | .mutbytes => some (.view .mutableBytes) | _ => none

/-- Interpret word-valued logical returns with the arithmetic mode at the
    defining site, including a local override of the enclosing file. -/
def Frame.Source.expression (s : Frame.Source) (input : Checked) : Result Expression.Source := do
  let some logical := s.body.logical | throw "requires a logical expression"
  let ps ← s.ports
  let some result := ps.getLast? | throw "requires one word result"
  unless result.ty == Ty.word && !result.entry && result.yes && !result.no &&
        logical.success == [result.name] && logical.failure.isEmpty do throw "requires one fresh success word"
  let params ← ps.dropLast.mapM fun a => do
    let some ty := surfaceType a.ty | throw "unsupported framed input"
    unless a.entry && a.yes && a.no && a.roots.isNone do throw "requires retained inputs"
    pure (a.name,ty)
  let parser := do
    let stmts ← Surface.block
    Surface.expect "<eof>"
    pure stmts
  let (stmts,_) ← Surface.Pass.finish parser {path := "<frame>", tokens := s.body.tokens}
  let f : Surface.CheckedFunction := {
    path := "", params := params.toArray, result := word
    decl := {name := default,isPublic := true,value := .function {body := .statements stmts}}}
  let mut types : Surface.TypeEnv := {domains := Std.HashMap.ofList [(word.spelling,⟨0,2^64-1⟩)]}
  let mut names := {}
  for token in s.body.tokens do
    let some target := s.resolve token.text | continue
    let some q := input.findProc? target | continue
    let some out := q.decl.args.getLast? | continue
    if out.ty != Ty.word || out.live then continue
    let args := q.decl.args.dropLast
    let some params := args.mapM (fun a => (surfaceType a.ty).map (a.name,·)) | continue
    types := {types with signatures := types.signatures.insert token.text {result := word,params := params.toArray}}
    names := names.insert token.text target
  return {types,fn := f,names,frame? := some s.signature,wrapping := logical.arithmetic == .wrapping}

def Expression.Source.concrete (c : Expression.Source) (named : Selection.Names) : Expression.Source :=
  if named.isEmpty then c else
    let names := c.names.fold (fun m key n =>
      match Selection.symbolOf named ⟨n,[]⟩ with
      | some symbol => m.insert key symbol
      | none => m) {}
    {c with names}

open Core.Reference FrameOccupancy in
theorem Expression.Certificate.returned {i : Nat} {f : Link.Place} (cert : Certificate c q)
    (actual : Composition.Returned q.decl args ok slots)
    (header : Expression.formals c = .ok fields) (field : fields[i]? = some f) :
    slots[i]?.join.isSome = (if ok then f.success else f.refusal) := by
  rw [cert.frame] at header
  cases header
  have inside := (List.getElem?_eq_some_iff.mp field).1
  have bound : i < q.decl.args.length := Nat.lt_of_lt_of_le inside (by simp [Nat.min_le_left])
  rw [List.getElem?_take_of_lt bound, Link.places, List.getElem?_map] at field
  simp only [Proc.slots,List.getElem?_append_left bound,Option.map_eq_some'] at field
  obtain ⟨slot,get,rfl⟩ := field
  have h := actual.present i slot get
  cases ok <;> exact h

end Vive.Compiler.Correspondence
