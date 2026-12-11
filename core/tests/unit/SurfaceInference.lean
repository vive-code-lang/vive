-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Inference
import Vive.Surface.Annotation.Decision
import Vive.Surface.Elaboration
import Vive.Surface.Declarations
import Vive.Surface.Host

open Vive.Surface

-- Adding whitespace after an incomplete hex token moves EOF by one column
-- without changing the tokens before it.
private def hexLookahead : Bool := Id.run do
  for scan in [lex, lexMixed] do
    for (source, tokens) in [("0x", [("0", 1), ("x", 2)]), ("0xa_", [("0xa", 1), ("_", 4)])] do
      for text in [source, source ++ " "] do
        let .ok ts := scan "hex.vive" text 1 | return false
        if ts.toList.map (fun t => (t.text, t.column)) != tokens ++ [("<eof>", text.length + 1)] then
          return false
  return true

#guard hexLookahead

private def check (text : String) : Except String CheckedModule := do
  let m ← parseModule "inference.vive" text
  Elaboration.check "inference.vive" m

-- An identifier named proc cannot turn a value module into a frame module.
#guard !(parseModule "mode.vive" "module m; # comment\npub f(proc:Bool)->Bool { return proc; }").isOk

-- Forwarding refers to a member of a single import alias.
#guard !(parseModule "target.vive" "module m; f = a.b.c();").isOk

-- An inferred input cannot carry an origin marker.
#guard !(parseModule "origin.vive" "module m; f(x@) { return x; }").isOk

private def domainPair := "module values;
pub domain A = 0..15;
pub domain B = 0..15;
pub test(a:A) -> A {
  u := 1;
  v := 2;
  l := A(u);
  r := B(v);
  return "

/-- A late equality merges two unanchored operands. A genuine anchor wins
    over both conversion hints. Otherwise two different hints conflict even
    when their nominal ranges are identical. -/
private def lateMerge : Bool := Id.run do
  let .ok ok := check (domainPair ++ "a + (u + v); }") | return false
  let h := ok.functions[0]!
  if h.bindings[(5,3)]? != some (.named "A") || h.bindings[(6,3)]? != some (.named "A") then
    return false
  let .error fail := check (domainPair ++ "A(u + v); }") | return false
  return (fail.splitOn "conflicting operand domains").length > 1

#guard lateMerge

/- One declared numeric domain still does not anchor a comparison. -/
#guard !(check "module values; domain N=0..9; pub f()->Bool { return 1 < 2; }").isOk
#guard (check "module values; domain N=0..9; pub f()->Bool { return N(1) < 2; }").isOk

/-- A payload shadows the outer name before discovery knows its type.
    Resolving the caller first or the helper first gives the same contract. -/
private def shadowedPayload (input body : String) : Bool := Id.run do
  let header := "module values; pub domain A=0..15; pub domain B=0..15; pub record Item { field:B; } "
  let helper := "test(work,value:A,target) -> Bool { " ++ body ++ " } "
  let caller := "pub run(work:" ++ input ++ ",value:A) -> Bool { return test(work,value,1); } "
  for declarations in #[helper ++ caller, caller ++ helper] do
    let .ok m := check (header ++ declarations) | return false
    let some f := m.functions.find? (·.decl.name.text == "test") | return false
    if f.params[2]!.2 != .named "B" then return false
  return true

#guard shadowedPayload "Result[B,B]"
  "answer := match work { Ok(value) => value == target; Err(_) => false; }; return answer;"
#guard shadowedPayload "Item" "if true { (value,) := work; return value == target; } return false;"

/-- The first operand or annotated binding has type A even before the
    receiver is known. That anchor fixes sink's type, selecting Read
    as a procedure and supplying the missing input contract. -/
private def anchoredProjection (parameter result body : String) (ty : Ty) : Bool := Id.run do
  let text := "module values; domain A=0..15; record Item { field:A; } sum Report { Read(A), Empty }
    sink(arg) { return arg; }
    Read(value:" ++ parameter ++ ") -> A { return 1; }
    drive(item) -> " ++ result ++ " { " ++ body ++ " }"
  let .ok checked := check text | return false
  let some sink := checked.functions.find? (·.decl.name.text == "sink") | return false
  let some drive := checked.functions.find? (·.decl.name.text == "drive") | return false
  return drive.params == #[("item",ty)] && sink.params == #[("arg",.named "A")] && sink.result == .named "A"

#guard anchoredProjection "Item" "A" "return item.field + sink(Read(item));" (.named "Item")
#guard anchoredProjection "Result[A,A]" "Result[A,A]"
  "value:A := item?; one := sink(value); two := sink(Read(item)); return Ok(0);" (.result (.named "A") (.named "A"))

/-- The comparison anchors a chain of replacements after the helper
    call. A separate setter waits for its caller's record type. Both
    helpers need their private signatures before ordinary checking. -/
private def replacementContracts : Bool := Id.run do
  let leaf := "Leaf(arg) { return 2; } "
  let field := "fieldValue() { return 3; } "
  let set := "update(r) -> Bool { r.value = fieldValue(); return true; } "
  let run := "pub run() -> Bool {
    p := 1; x := 1; y := 1;
    x = y; y = Leaf(p); p = A(2);
    if x < A(3) { return update(Item(1)); }
    return false;
  } "
  for body in #[leaf ++ field ++ set ++ run, run ++ set ++ field ++ leaf] do
    let .ok m := check ("module values; pub domain A=0..15; record Item { value:A; } sum Report { Leaf(A), Empty } " ++ body) | return false
    let some f := m.functions.find? (·.decl.name.text == "Leaf") | return false
    let some g := m.functions.find? (·.decl.name.text == "fieldValue") | return false
    if f.params != #[("arg", .named "A")] || f.result != .named "A" || g.result != .named "A" then return false
  return true

#guard replacementContracts

private def contracts := "module values;
pub domain A = 0..15;
pub domain B = 0..15;
pick[T](flag:Bool,x:T) -> T { if flag { return x; } return 0; }
pass(flag,x) -> A { return pick(flag,x); }
test(x:A) -> Result[A,A] { if x < 5 { return Ok(x); } return Err(x); }
pub run(x:A,y:B) -> A {
  first := pick(false,y);
  z := match test(x) { Ok(x) => pass(true,x); Err(_) => pass(false,A(first)); };
  return z;
}"

/-- Both instances have the same numeric bounds. Misrouting the call or
    changing the binder's name must still invalidate its source proof. -/
private def checkContracts : Except String Unit := do
  let m ← check contracts
  let instances := m.instances
  for f in m.functions do
    if let .error issue := Annotation.certify m.types instances f then throw (reprStr issue)
  let some pass := m.functions.find? (·.decl.name.text == "pass") | throw "missing pass"
  let .function {body := .statements #[.ret _ (some call)],..} := pass.decl.value | throw "missing call"
  let some (.procedure callee) := (pass.info call).call | throw "missing target"
  let some origin := instances[callee]? | throw "no numeric instance"
  unless origin.argument == .named "A" && pass.params.map (·.2) == #[.named "Bool",.named "A"] do
    throw "private contract confused fixed and numeric positions"
  let wrong := instances.insert callee {origin with argument := .named "B"}
  if (Annotation.certify m.types wrong pass).isOk then throw "accepted incorrect binder"
  let badInfo := {(pass.info call) with call := some (.procedure "pass")}
  let forged := {pass with exprs := pass.exprs.insert call.site.key badInfo}
  if (Annotation.certify m.types instances forged).isOk then throw "accepted unrelated target"
  let some run := m.functions.find? (·.decl.name.text == "run") | throw "missing run"
  let .function {body := .statements #[_,.bind _ _ (.matchValue _ _ arms),_],..} := run.decl.value
    | throw "missing match"
  let bad := arms[1]!.2.2.2
  let changed := {run with exprs := run.exprs.erase bad.site.key}
  if (Annotation.certify m.types instances changed).isOk then throw "accepted missing annotation in second arm"

#guard checkContracts.isOk

/-- The launch supplies the worker's input. A use of its awaited
    result fixes a different nominal output and another private input. -/
private def inferredWorker : Bool := Id.run do
  let header := "module workers; pub domain N=0..15; pub domain A=0..15; pub domain Launch=0..0; "
  let workers := "worker(x) { return 1; } sink(y) { return A(2); } "
  let caller := "pub run(x:N) -> Result[A,Launch] !{spawn} {
    scope jobs {
      child := (spawn jobs { return worker(x); })?;
      value := await child;
      extra := sink(value);
      return Ok(value+extra);
    }
  } "
  for decls in #[workers ++ caller, caller ++ workers] do
    let .ok m := check (header ++ decls) | return false
    let some w := m.functions.find? (·.decl.name.text == "worker") | return false
    let some sink := m.functions.find? (·.decl.name.text == "sink") | return false
    if w.params != #[("x", .named "N")] || w.result != .named "A" || sink.params != #[("y", .named "A")] then
      return false
  return true

#guard inferredWorker

/-- The lane result anchors an omitted identity inside an operand.
    Every packed input also shares the result type. -/
private def laneContracts : Bool := Id.run do
  let header := "module packed; pub domain Word=0..18446744073709551615; "
  let helpers := "id(x){ return x; } mix(a,b){ return lane.add(id(a),b,8); } "
  let caller := "pub run(a:Word) -> Word { return mix(a,1); } "
  for decls in #[helpers ++ caller, caller ++ helpers] do
    let .ok m := check (header ++ decls) | return false
    unless m.functions.all (fun f => f.result == .named "Word" && f.params.all (·.2 == .named "Word")) do
      return false
  return true

#guard laneContracts

private def jobs := "module workers;
pub domain N = 0..255;
pub domain Launch = 0..0;
get(view input:Bytes)->N { return N(input[0]); }
pub window(edit input:Bytes,i:N)->N { return get(input[0..i]); }
pub wait(view input:Bytes)->Result[N,Launch] !{spawn} {
  scope jobs {
    child := (spawn jobs { return get(input); })?;
    value := await child;
    return Ok(value);
  }
}"

private def taskContracts : Except String Unit := do
  let m ← check jobs
  for f in m.functions do
    if let .error issue := Annotation.certify m.types m.instances f then throw (reprStr issue)
  let some waiter := m.functions.find? (·.decl.name.text == "wait") | throw "missing waiter"
  let .function {body := .statements #[.taskScope _ #[_,.bind _ _ (.awaitTask _ (.name n)),_]],..} :=
    waiter.decl.value | throw "missing observation"
  let changed := {waiter with origins := waiter.origins.insert n.toSite.key n}
  if (Annotation.certify m.types m.instances changed).isOk then throw "accepted the wrong launch site"

private def hostPaths : Except String Unit := do
  let m ← parseModule "host.vive" "module records;
    pub same(view r:host Row) -> Bool {
      view names := r.names;
      return names[0] == r.names[1];
    }"
  let schemas : TypeEnv := {hosts := Std.HashMap.ofList [("Row",Host.indexFields #[("names",.hostSlice .text)])]}
  let checked ← Elaboration.check "host.vive" m schemas
  let f := checked.functions[0]!
  if let .error issue := Annotation.certify checked.types checked.instances f then throw (reprStr issue)
  let wrong := Host.indexFields #[("names",.hostSlice (.host "Row"))]
  let changed := {checked.types with hosts := schemas.hosts.insert "Row" wrong}
  if (Annotation.certify changed checked.instances f).isOk then throw "accepted a different host payload"

#guard taskContracts.isOk
#guard hostPaths.isOk

/-- The earlier projection cannot type-check until its subscriber learns
    the inner record from a later caller. A local alias must keep the wakeup. -/
private def chain := "module values;
pub domain N = 0..15;
pub record Item { field:N; }
pub record Box { inner:Item; }
first(item) -> N { return item.field; }
second(box) -> N { saved := box; return first(saved.inner); }
pub run(input:Box) -> N { return second(input); }"

private def subscriptions : Bool := Id.run do
  let .ok m := check chain | return false
  return m.functions[0]!.params == #[("item",.named "Item")] &&
    m.functions[1]!.params == #[("box",.named "Box")] &&
    m.functions.all (fun f => (Annotation.certify m.types m.instances f).isOk)

#guard subscriptions

-- Only an untyped binding can introduce an outcome's failure block.
private def bindingSyntax (stmt : String) :=
  parseModule "binding.vive" ("module binding; pub f(x:D)->D { " ++ stmt ++ " return x; }")

#guard !(bindingSyntax "y:D := x else;").isOk
#guard !(bindingSyntax "y := x; y = x else;").isOk
#guard (bindingSyntax "Done := probe(x) else { return x; }").isOk

-- A braced match starts with a pattern in all three positions.
#guard ["match x {}", "return match x {};", "y := match x {};"].all fun stmt =>
  !(parseBody "match.vive" ("{ " ++ stmt ++ " }") 1).isOk

-- The carrier of ~0 depends on the specialization. Every intermediate
-- constant is still checked in its own nominal domain.
private def complements : Bool := Id.run do
  let scheme := "module flip; pub flip[T](x:T) -> T { return x ^ ~0; }"
  let .ok src := parseModule "flip.vive" scheme | return false
  let .ok req := Elaboration.checkScheme "flip.vive" src src.declarations[0]! | return false
  let .ok m := check (scheme ++ "
    pub domain Word = 0..18446744073709551615;
    pub domain Small = -4..3;
    pub wide(x:Word) -> Word { return flip(x); }
    pub small(x:Small) -> Small { return flip(~x); }") | return false
  return !req.unsigned && m.functions.all (fun f => (Annotation.certify m.types m.instances f).isOk)

#guard complements
#guard !(check "module m; pub domain Byte=0..255; pub f()->Byte { return ~~0; }").isOk
#guard !(check "module m; pub f(x:Bool)->Bool { return ~x; }").isOk
