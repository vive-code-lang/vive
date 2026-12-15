-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Diagnostics
import Vive.Core.Reference.Host

open ViveProofs Vive.Core Vive.Compiler.Correspondence

run_cmd
  let files ← Vive.Source.load "../../core/tests/integration/source_forms/propagate.vive"
  let proof ← IO.ofExcept (Diagnostics.certify files "host")
  let some acquire := Selection.symbolOf proof.named ⟨"acquire",[]⟩
    | throwError "missing specialized acquire"
  let (result,_) ← IO.ofExcept (runHostObserved proof.input "host" [.word 2])
  let (path,txt) := files.texts.head!
  let number := (txt.splitOn "\n").findIdx (·.trim == "fault") + 1
  let site : Diagnostics.Site := ⟨acquire,s!"{path}:{number}","acquire"⟩
  unless result.fault == some site.message do
    throwError "expected {site.message}, got {reprStr result.fault}"

  -- Put the private callee's fault on the line of its declaration.
  -- All instructions and their control flow stay valid.
  let move (q : CheckedProc) := {q with decl := {q.decl with
    body := q.decl.body.map fun l => if l.location == site.location then
      {l with location := q.decl.location} else l}}
  let changed := {proof.graph with procs := proof.graph.procs.map move}
  let sel ← IO.ofExcept (Selection.validate (Selection.standalone proof.input) proof.input changed proof.named "host")
  let translation ← IO.ofExcept (Whole.certify proof.catalog sel)
  if (Diagnostics.check translation).isOk || (Diagnostics.checkOrigins files sel).isOk then
    throwError "accepted a fault moved to its declaration header"

  let renamed := {proof.graph with procs := proof.graph.procs.map fun q =>
    if q.decl.name == acquire then {q with decl := {q.decl with sourceName := "forged"}} else q}
  let sel ← IO.ofExcept (Selection.validate (Selection.standalone proof.input) proof.input renamed proof.named "host")
  let translation ← IO.ofExcept (Whole.certify proof.catalog sel)
  if (Diagnostics.check translation).isOk || (Diagnostics.checkOrigins files sel).isOk then
    throwError "accepted a forged lexical worker name"

  -- The lexical fault lies inside a lifted closure on the same physical
  -- line as its declaration. Check the recorded token column as well.
  let callback ← Vive.Source.load "../../core/tests/integration/foreign_callback/lines.vive"
  discard <| IO.ofExcept (Diagnostics.certify callback "cancel")

  -- An imported generic helper follows a static family. Expanding the
  -- family changes its position in the intermediate source text.
  let algebra ← Vive.Source.load "../../core/bench/set-algebra/trace.vive"
  discard <| IO.ofExcept (Diagnostics.certify algebra "set_trace")

run_cmd
  -- A lexical rename changes the selected entry symbol.
  -- A self-comparison requests no worker. CRLF, a Unicode comment
  -- and an inline label determine the fault site.
  let path := "Δ: module.vive"
  let text := "pub proc original in key:word ok = err =\r\n  value.eq key key -> doomed doomed\r\n  # 三\r\n  doomed: fault\r\nend\r\n"
  let names : Vive.Source.FileNames := {own := {procedures := Std.HashMap.ofList [("original","linked_entry")]}}
  let files : Vive.Source.Files := {texts := [(path,text)], names := Std.HashMap.ofList [(path,names)]}
  unless CoreSyntax.File.standalone text do throwError "expected physical Core text"
  let g ← IO.ofExcept (Vive.Compiler.fromFiles files)
  unless Diagnostics.Specialization.noKeys g do throwError "unexpected structural key dependency"
  let (report,_) ← IO.ofExcept (runHostObserved g "linked_entry" [.word 2])
  unless report.fault == some "Δ: module.vive:4: fault in procedure 'original'" do
    throwError "incorrect physical source fault {reprStr report.fault}"

run_cmd
  -- A snapshot with imports derives and populates the frame tables
  -- while retaining the name and position of a generic callee.
  let main := "import dep (stop)\npub proc main in - ok - err -\n  call stop<word> ?\n  return ok\nend"
  let dep := "pub proc stop<T> in - ok - err -\n\n  # a note\n  doomed: fault\nend"
  let raw := Diagnostics.Captured.snapshot [("main.vive",main),("dep.vive",dep)]
    (Std.HashMap.ofList [("main.vive",["dep.vive"])])
  let files ← IO.ofExcept (raw.bindFrameImports)
  unless files.preparedFrames.contains "dep.vive" && files.frameImports.contains "dep.vive" &&
      CoreSyntax.File.standalone dep do throwError "expected prepared physical files"
  let g ← IO.ofExcept (Vive.Compiler.fromFiles files)
  let (report,_) ← IO.ofExcept (runHostObserved g "main" [])
  let (_,names) ← IO.ofExcept (Diagnostics.lowerKeysNamed g "main")
  let some stop := Selection.symbolOf names ⟨(files.names.getD "dep.vive" {}).declarationSymbol "stop",[.word]⟩ | throwError "missing imported worker"
  unless stop != "stop" do throwError "expected a specialized imported worker"
  unless report.fault == some "dep.vive:4: fault in procedure 'stop'" do
    throwError "incorrect prepared fault {reprStr report.fault}"
  let request : Vive.Compiler.Rendered.Request := {
    symbol := "vive_main", options := {optimizer := {debugInfo := some {stepping := true}}}}
  let group ← IO.ofExcept (request.emit g "main")
  let single ← IO.ofExcept (renderExport g "main" "vive_main" [] request.placement (options := request.options.optimizer))
  for unit in [group,single] do
    unless (unit.code.splitOn "\n").contains "#line 4 \"dep.vive\"" do
      throwError "missing source position for the imported fault in the debug export"

run_cmd
  let header := "pub proc main in data:buffer<word> ok data err data"
  let child := "proc visit<T> in data:mutslice<T> ok data err data"
  let finish := ["  return ok","end"]
  -- Pair discovery runs before resident discovery. Within a pass,
  -- the first failing row in source order supplies the diagnostic.
  for (lines,row) in [
      ([header,"  edit.call missing data 0 ?","  edit.call later data 1 ?"] ++ finish,2),
      ([child,"  call missing data ?"] ++ finish,2),
      ([child,"  split.call missing data 0 ?"] ++ finish,2),
      ([header,"  edit.call earlier data 0 ?","  ranges.call missing data 0 1 2 3 ?"] ++ finish,3),
      ([child] ++ finish ++ ["bind visit<word> missing"],4)] do
    let text := String.intercalate "\n" lines
    match Vive.Compiler.fromFiles {texts := [("slices.vive",text)]} with
    | .ok _ => throwError "accepted a missing slice adapter target"
    | .error msg =>
      unless msg == s!"slices.vive:{row}: unknown procedure 'missing'" do
        throwError "wrong failing slice adapter or location {msg}"

run_cmd
  let dispatch ← Vive.Source.load "../../core/examples/dispatch.vive"
  let (path,source) := dispatch.texts.head!
  let text := source.replace "in write7 write11 with" "in write7 missing with"
  let number := (text.splitOn "\n").findIdx (·.trim.startsWith "dispatch ") + 1
  let .error msg := Vive.Compiler.fromFiles {texts := [(path,text)]}
    | throwError "accepted an unknown dispatch target"
  unless msg == s!"{path}:{number}: unknown procedure 'missing'" do
    throwError "incorrect dispatch diagnostic {msg}"

run_cmd
  -- The expanded module has eleven rows. The malformed token is on
  -- the sixth row of the original file.
  let path := "names: with spaces.vive"
  let text := "static for n in [a, b, c]\n  fn id_{n}(x:word) -> v:word\n    v = x\n\npub fn broken(x:word) -> v:word\n  v = @\n"
  let .error msg := Vive.Compiler.fromFiles {texts := [(path,text)]}
    | throwError "accepted malformed body following a declaration family"
  let cause := "S_SYNTAX: expected an identifier, found '@'"
  unless msg == s!"{path}:6:7: {cause}" do throwError "shifted source row {msg}"

  -- A nested imported fragment changes indentation and substitutes a
  -- longer identifier before the malformed token.
  let unit := "fragment Output(dst)\n      dst = @\npub fragment Outer(name)\n    expand Output(name)\n"
  let caller := "import template (Outer)\npub fn broken(x:word) -> longer:word\n  expand Outer(longer)\n"
  let snapshot : Vive.Source.Files := {
    texts := [("caller.vive",caller),("template.vive",unit)]
    dependencies := Std.HashMap.ofList [("caller.vive",["template.vive"])] }
  let files ← IO.ofExcept (snapshot.bindFrameImports)
  let .error msg := Vive.Compiler.fromFiles files
    | throwError "accepted malformed imported fragment"
  unless msg == s!"template.vive:2:13: {cause}" do throwError "shifted source token {msg}"

run_cmd
  -- The parent reaches a faulting call after collecting both children.
  -- "branch" selects the stock scheduler in the public host runner.
  let text := String.intercalate "\n" [
    "proc fail in - ok - err -", "  branch bad normal", "bad:", "  fault",
    "normal:", "  return ok", "end",
    "proc idle in - ok - err -", "  return ok", "end",
    "pub proc main in - ok - err - !{spawn}", "  parallel idle | idle -> done refused refused refused refused",
    "done: call fail ?", "  return ok", "refused: return err", "end"]
  let proof ← IO.ofExcept (Diagnostics.certify {texts := [("fork.vive",text)]} "main")
  unless proof.graph.procs.any Capabilities.usesSchedule &&
      proof.graph.procs.any (fun q => q.code.any (· matches .step .joinStart ..)) do
    throwError "expected a scheduled entry with a joined pair"
  let some fail := Selection.symbolOf proof.named ⟨"fail",[]⟩ | throwError "missing faulting worker"
  let (report,_) ← IO.ofExcept (runHostObserved proof.input "main" [])
  let expected := (Diagnostics.Site.mk fail "fork.vive:4" "fail").message
  unless report.fault == some expected do
    throwError "expected {expected} after join, got {reprStr report.fault}"
  let request : Vive.Compiler.Rendered.Request := {
    symbol := "vive_main", options := {optimizer := {debugInfo := some {stepping := true}}}}
  let single ← IO.ofExcept (renderExport proof.input "main" "vive_main" [] request.placement (options := request.options.optimizer))
  unless (single.code.splitOn "\n").contains "#line 12 \"fork.vive\"" do
    throwError "missing debugger marker at the parallel launch"

run_cmd
  -- Preparation of a later procedure may fail while an earlier
  -- procedure is being resolved. The earlier body's first error wins.
  for (operation,cause) in [("set missing 7","unknown slot 'missing'"),
      ("call missing ?","unknown procedure 'missing'")] do
    let text := String.intercalate "\n" [
      "pub proc first in - ok - err -","  " ++ operation,"  set other 11","  return ok","end",
      "pub proc later in - ok - err -","  call absent ?","  return ok","end"]
    let .error msg := Vive.Compiler.fromFiles {texts := [("order.vive",text)]}
      | throwError "accepted invalid procedure"
    unless msg == s!"order.vive:2: {cause}" do throwError "incorrect first diagnostic {msg}"

run_cmd
  -- Generated temporary names can coincide with programmatic slots.
  -- The conflict concerns the whole procedure, whose header owns it.
  let cases_ := [
    ("7", "proc id in n:word ok n:word err n:word", [], ScalarInputs.literalSlot 8, "call literal"),
    ("_", "proc id in n ok n:word err -", ["  set n 9"], "unused result 8.1", "discarded result")]
  for (actual,header,body,name,cause) in cases_ do
    let main := ["pub proc main in - ok - err -", s!"  call id {actual} ?", "  return ok", "end"]
    let text := String.intercalate "\n" (main ++ [header] ++ body ++ ["  return ok", "end"])
    let inject (p : Program) : Result Program := pure {p with procs := p.procs.map fun d =>
      if d.name == "main" then {d with locals := [{name, ty := .word}]} else d}
    let files : Vive.Source.Files := {texts := [("conflict.vive",text)]}
    discard <| IO.ofExcept (Vive.Compiler.fromFiles files)
    let .error msg := Vive.Compiler.fromFiles files inject | throwError "accepted reserved name {name}"
    unless msg == s!"conflict.vive:1: reserved {cause} name in procedure" do
      throwError "incorrect diagnostic for reserved name {name}: {msg}"

run_cmd
  -- Offer an old procedure even for the edited key. Resolution of
  -- the changed source precedes the cache lookup.
  let text := "pub proc first in - ok - err -\n  return ok\nend"
  let original ← IO.ofExcept (Vive.Compiler.fromFiles {texts := [("cache.vive",text)]})
  let old := original.procs.head!
  let source := text.replace "return ok" "call missing ?\n  return ok"
  let file ← IO.ofExcept (Vive.Source.parse source (some "cache.vive"))
  let decls ← IO.ofExcept (Vive.Frontend.declarations [file])
  let memo : Vive.Core.Admission.Memo := {restore := fun _ _ => some old}
  let .error msg := checkPackage decls.program {} memo
    | throwError "reused an invalid edit"
  unless msg == "cache.vive:2: unknown procedure 'missing'" do throwError "masked resolution error {msg}"

run_cmd
  -- Moving a faulting callee changes both the source position and
  -- the runtime symbol. The corresponding issuing PC is the same.
  let text := String.intercalate "\n" [
    "proc stop in - ok - err -", "  fault", "end",
    "pub proc main in - ok - err -", "  call stop ?", "  return ok", "end"]
  let moved := "\n\n" ++ text.replace "stop" "moved"
  let name := fun s => if s == "stop" then "moved" else s
  let p ← IO.ofExcept (Vive.Compiler.fromFiles {texts := [("left.vive",text)]})
  let q ← IO.ofExcept (Vive.Compiler.fromFiles {texts := [("right.vive",moved)]})
  discard <| IO.ofExcept (Link.certify p q name "main")
  discard <| IO.ofExcept (Move.certify p q name "main")
  let run (graph : Checked) := do
    let main ← graph.procedure "main"
    Reference.Machine.exec graph {} 8 (Reference.Machine.frame main #[]) [] {}
  let .ok (.fault original,_) := run p | throwError "missing source fault"
  let .ok (.fault linked,_) := run q | throwError "missing relocated fault"
  let src ← IO.ofExcept (p.procedure "stop")
  let predicted := Diagnostics.Linking.relocated q name (Reference.Machine.frame src #[])
  unless original == "left.vive:2: fault in procedure 'stop'" &&
      linked == "right.vive:4: fault in procedure 'moved'" && predicted == some linked do
    throwError "incorrect linked fault diagnostics {original} {linked}"

run_cmd
  -- The entry-state builder uses the slot location, falling back to the
  -- procedure header for slots without their own source location.
  let text := "pub proc main in - ok - err -\n  return ok\nend"
  let graph ← IO.ofExcept (Vive.Compiler.fromFiles {texts := [("entry.vive",text)]})
  let d := (← IO.ofExcept (graph.procedure "main")).decl
  for (loc,expected) in [(some "bindings:3","bindings:3"),(none,"entry.vive:1")] do
    let slot : Slot := {
      name := "sample", ty := .bytes, live := true, location := loc, origins := some (.exact "absent" ())}
    let .error msg := Check.entrySlot d slot | throwError "accepted an unknown initial loan"
    unless msg == s!"{expected}: unknown slot 'absent' (initial loan of 'sample' in procedure 'main')" do
      throwError "incorrect initial loan location {msg}"

run_cmd
  -- Both branches read an uninitialized result. The refusal edge
  -- is visited first, even when its label follows the success label.
  let missing := "'x' is not definitely live (possibly moved, dropped, or uninitialized)"
  let branch := ["pub proc main in x ok x:word err x:word","  branch good bad","good: return ok","bad: return err","end"]
  -- A question mark propagates refusal before the subsequent set.
  let propagated := ["pub proc main in v:word x ok v:word x:word err v:word x:word","  lt v 1 ?",
    "  set x 3","  return ok","end"]
  for (source,expected) in [
      (branch,s!"flow.vive:4: {missing} (main/bad: return err)"),
      (propagated,s!"flow.vive:2: {missing} when '?' returns err from procedure 'main' (main/0: lt v 1 else return err)")] do
    let files : Vive.Source.Files := {texts := [("flow.vive",String.intercalate "\n" source)]}
    let .error msg := Vive.Compiler.fromFiles files | throwError "accepted a missing result"
    unless msg == expected do throwError "incorrect flow diagnostic {msg}"

run_cmd
  -- Both public headers are well-formed individually. The second
  -- cannot install its parameter sites over the first worker's body.
  let first := "module a\npub fn same(x:bool):bool => x"
  let second := "module b\n\n\n\npub fn same(y:bool):bool => y"
  let files : Vive.Source.Files := {texts := [("first.vive",first),("second.vive",second)]}
  let .error msg := Vive.Compiler.fromFiles files | throwError "overwrote a registered header"
  unless msg == "second.vive:5: duplicate procedure 'same'" do throwError "wrong declaration site {msg}"
