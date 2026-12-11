-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.CommandSource
import Vive.Core.Declarations.Linked
import Vive.Std.GrantSyntax
import Vive.Core.CallEffects.Permissions
import Vive.Compiler.Inspect.Difference
import Vive.Compiler.Load
import Vive.Core.DebugInfo
import Vive.Core.Declarations.Encoding

/-! Point queries use the same slot and grant transfers as admission. Candidate
    lines are checked in separate copies of the captured import closure. -/
namespace Vive.Compiler.Inspect

open Core
open JsonOutput (Value encode object)

def usage := "vive inspect FILE PROCEDURE (PC | line:N) [--shorten] [--try LINE]..."

def options? : List String → Option (Bool × List String)
  | [] => some (false,[])
  | "--shorten" :: more => (options? more).map fun (_,lines) => (true,lines)
  | "--try" :: line :: more => (options? more).map fun (shorten,lines) => (shorten,line :: lines)
  | _ => none

open Vive.Std.GrantSyntax (grantWords)

structure Effects extends CallPolicies where
  byteBankWrites : Std.HashMap String (List Nat)
  withoutErr : Std.HashSet String

def Effects.ofChecked (p : Checked) : Result Effects := do
  let instances ← p.methodInstances
  return ⟨← p.callPolicies instances, ← BankEffects.byteBankWrites p p.proceduresByName (fun _ => true), p.withoutErr⟩

/-- The entry editor and site trials report the same permissions. An open
    type can acquire a thread-affine provider when instantiated. -/
def Effects.permissions (e : Effects) (q : CheckedProc) (types : List Ty) :
    List (String × Option Bool) :=
  let permission := fun (r : CallRestrictions) =>
    if r.external types then some false else match r.callEffect q.decl.name types with
    | .safe => if types.all TypeGrowth.isGround then some true else none
    | .excluded => some false
    | .conditional => none
  let fault := match e.faults.callEffect q.decl.name types with
    | .safe => some false | .excluded => some true | .conditional => none
  [("mayFault", fault), ("workerSafe", permission e.workers), ("isolated", permission e.isolation)]

def grantReport (q : CheckedProc) : Value :=
  let c := q.decl.capabilities
  object [("entry",encode (grantWords c.entry)), ("ok",encode (grantWords c.yes)),
          ("err",encode (grantWords c.no))]

def Effects.report (e : Effects) (q : CheckedProc) (types : List Ty) : Value :=
  object <| ((e.permissions q types).map fun (n,v) => (n,encode v)) ++
    [("deadlockFree",encode q.decl.deadlockFree),
    ("providerEffect",encode (q.decl.providerEffect.map (·.effect))),
    ("byteBankWrites",encode (e.byteBankWrites.getD q.decl.name [])),
    ("withoutRefusal", encode (e.withoutErr.contains q.decl.name)),
    ("grants", grantReport q)]

private def origin (roots : LoanOrigin String (Option Nat)) : Value :=
  let kind := match roots with | .exact .. => "exact" | .alternatives .. => "any" | .product .. => "pair"
  let field := match roots with | .exact _ f => f | _ => none
  object [("kind", encode kind), ("parents", encode roots.roots), ("field", encode field)]

private def declaredOrigin (slot : Slot) (name : String → String := id) : Option Value :=
  slot.origins.map fun roots => origin (Id.run (roots.mapM (pure ∘ name) (fun _ => none)))

private def frame (records : List Record) (d : Proc) (states : Check.Live) : List Value := Id.run do
  let slots := d.slots.toArray
  let name := fun i : Nat => slots[i]!.name
  let mut held := Array.replicate slots.size ([] : List String)
  for (s,i) in states.toList.zipIdx do
    for parent in s.parents do held := held.modify parent (name i :: ·)
  return states.toList.zipIdx.map fun (s,i) =>
    let slot := slots[i]!
    let state := match s with
      | .vacant => "vacant" | .maybeScalar => "maybe" | .partitioned .. => "partitioned" | _ => "live"
    let access := if slot.ty.isExclusiveView then "exclusive" else if slot.ty.isBorrowed then "shared"
      else if slot.ty.owns then "owned" else "scalar"
    let dependency := match s with
      | .loan roots => origin (roots.map name)
      | .child root first => object [("kind", encode "child"), ("parents", encode [name root]), ("first", encode (name first))]
      | .partitioned roots _ => object [("kind", encode "partitioned"), ("parents", encode (roots.map name))]
      | _ => .null
    let requiresLive := fun ok =>
      if i < d.args.length then encode (d.liveOnExit ok slot)
      else if slot.canForget || slot.byteSource.isSome then .null else encode false
    let permission := fun (k : Requirements.Property) => (k.name,encode (k.parameters records slot.ty))
    let place := slot.placeHome.map fun (parent,field) =>
      object [("parent",encode (name parent)),("field",encode field)]
    object [("name", encode slot.name), ("sourceName", encode ((d.sourceSlots.lookup slot.name).getD slot.name)),
      ("type", encode slot.ty.spelling), ("state", encode state), ("access", encode access),
      ("origin", dependency), ("declaredOrigin", encode (declaredOrigin slot)),
      ("place", encode place), ("heldBy", encode held[i]!.reverse),
      ("typePermissions", object ([.duplicate, .forget, .dispose, .mobile, .sharedElement].map permission)),
      ("requiredLive", object [("ok", requiresLive true),("err", requiresLive false)])]

def callInfo (p : Checked) (e : Effects) (target : CheckedProc) (types : List Ty)
    (actuals : List String) : List (String × Value) :=
  let d := target.decl
  let bindings := (d.args.map (·.name)).zip actuals
  let mapping := (d.args.zip actuals).zipIdx.map fun ((formal,actual),i) =>
    let from_ := declaredOrigin formal (fun n => (bindings.lookup n).getD n)
    let readOnly := if formal.live && formal.ty.isScalar then
      some (ScalarInputs.acceptsReadOnly p target i) else none
    object [("formal",encode formal.name),("actual",encode actual),("origin",encode from_),
      ("scalarReadOnly",encode readOnly),
      ("entry",encode formal.live),("ok",encode (d.liveOnExit true formal)),
      ("err",encode (d.liveOnExit false formal))]
  [("procedure",encode d.name),("types",encode (types.map Ty.spelling)),
   ("bindings",encode mapping),("effects",e.report target types)]

private def callAt (p : Checked) (e : Effects) (q : CheckedProc) (pc : Nat) : Option Value := do
  let .step (.call name types args windows) yes no := q.code[pc]! | none
  let target ← p.findProc? name
  let slots := (ValueInputs.bodyScope q.decl).slots.toArray
  return object <| callInfo p e target types (args.map fun i => slots[i]!.name) ++ [
    ("requiresIsolation",encode q.decl.body[pc]!.isolatedCall),
    ("permits",encode (q.decl.body[pc]!.effectLimit.map (·.map Core.Effects.Permit.spelling))),
    ("ok",encode yes),("err",encode no),("preflight",if windows.isEmpty then .null else encode no)]

private def select (q : CheckedProc) (selector : String) : Result (List Nat) := do
  if let some pc := selector.toNat? then
    if pc < q.code.size then return [pc]
    throw s!"no PC {pc} in '{q.decl.name}'"
  if let ["line",n] := selector.splitOn ":" then
    if let some number := n.toNat? then
      let loc := s!"{q.decl.origin}:{number}"
      let pcs := (List.range q.code.size).filter (q.decl.body[·]!.location == loc)
      unless pcs.isEmpty do return pcs
      throw s!"no instruction in '{q.decl.name}' at {loc}"
  throw "expected a zero-based PC or line:N"

structure Site where
  pc : Nat
  body : Proc
  live : Option Check.Live
  held : Option IR.Grants
  owners : List Nat

/-- Replay the procedure once for all selected sites, including unfinished branches. -/
def sites (p : Checked) (q : CheckedProc) (e : Effects) (pcs : List Nat) :
    Result (List Site) := do
  let body := ValueInputs.bodyScope q.decl
  let states ← Check.flowStates p.declarations body q.code e.withoutErr
  let protocol ← Capabilities.states p e.faults.names q
  return pcs.map fun pc =>
    let held : Option IR.Grants := protocol[pc]?.map fun c => ⟨c.1.2,c.2.1,c.2.2⟩
    ⟨pc,body,states[pc]!,held,q.unwindAt pc⟩

/-- Execution state shared by point inspection and full typed-hole reports. -/
def Site.stateFields (site : Site) (records : List Record) : List (String × Value) :=
  [("reachable",encode site.live.isSome),("slots",encode (site.live.map (frame records site.body))),
   ("owners",encode (site.owners.map fun i => site.body.slots[i]!.name)),
   ("heldGrants",encode (site.held.map grantWords))]

private def siteReports (p : Checked) (q : CheckedProc) (e : Effects) (pcs : List Nat) :
    Result (List Value) := do
  let snapshots ← sites p q e pcs
  let targets := p.proceduresByName
  return snapshots.map fun site =>
    let pc := site.pc
    let s := Requirements.select targets e.faults q.code[pc]! pc
    let passed := s.bind fun use => use.transferred <|> use.conditional.map Prod.snd
    let unwind := passed.map fun xs => (site.owners.filter (!xs.contains ·)).map fun i => site.body.slots[i]!.name
    let obligations := s.toList.flatMap (Requirements.Site.uses q p)
    let line := q.decl.body[pc]!
    object <| [("pc",encode pc),("location",encode line.location),("instruction",encode line.words)] ++
      site.stateFields p.records ++ [("unwindOnFault",encode unwind),
      ("obligations",encode (obligations.map (Declarations.requirement true))),
      ("call",encode (callAt p e q pc))]

def replaceLine (sources : Source.Texts) (loc replacement : String) : Result (String × String) := do
  if replacement.contains '\n' then throw "expected one replacement line"
  let some (path,n) := sourceLine? loc | throw s!"no authored line at {loc}"
  let some text := sources.lookup path | throw s!"no captured source for {loc}"
  let lines := (text.splitOn "\n").toArray
  let some original := lines[n-1]? | throw s!"no authored line at {loc}"
  let indent := original.takeWhile Char.isWhitespace
  let changed := String.intercalate "\n" (lines.set! (n-1) (indent ++ replacement.trimLeft)).toList
  return (path,changed)

structure Point where
  original : CheckedProc
  location : String
  fields : List (String × Value)

/-- Compare the selected procedure. An edit to a fragment can also
    affect other procedures, which the package-level query compares. -/
private def Point.accepted (point : Point) (replacement : String)
    (graph : Checked) : Result (Bool × Value) := do
  let before := point.original
  let q ← graph.procedure before.decl.name
  let diff := codeDifference? before.decl q.decl before.code q.code
  let same := diff.isNone
  let effects ← Effects.ofChecked graph
  let calls ← q.filterMapReachable fun _ pc =>
    if q.decl.body[pc]!.location == point.location then callAt graph effects q pc else none
  return (same,object <| [("line",encode replacement),("admitted",encode true),
    ("sameBody",encode same),("calls",encode calls)] ++ diff.toList.map fun d => ("difference",encode d))

def Point.trial (point : Point) (replacement : String) (admission : Result Checked) : Value :=
  match admission.bind (point.accepted replacement) with
  | .ok (_,row) => row
  | .error reason => object [("line",encode replacement),("admitted",encode false),("reason",encode reason)]

def Point.report (point : Point) (trials : List Value) :=
  object (("trials",encode trials) :: point.fields)

def point (sources : Source.Texts) (p : Checked) (name selector : String) : Result Point := do
  let q ← p.procedure name
  let pcs ← select q selector
  let e ← Effects.ofChecked p
  let sites ← siteReports p q e pcs
  let loc := q.decl.body[pcs.head!]!.location
  let line := (sourceLine? loc).bind fun (file,n) =>
    (sources.lookup file).bind fun src => (src.splitOn "\n")[n-1]?
  return ⟨q,loc,[("procedure",encode name),("sourceName",encode q.decl.sourceName),
    ("location",encode loc),("source",encode line),("effects",e.report q (q.decl.params.map Ty.var)),
    ("sites",encode sites)]⟩

private structure RangeEdit where
  start : Nat
  stop : Nat
  text : String

/-- Where the omitted inputs of one positional run come from. -/
private inductive Supply where
  | scope
  | fields (path : String) (locals : Bool)
  | literal (spelling : String)
  deriving BEq

private def Supply.spelling : Supply → String
  | .scope => ".."
  | .fields path locals => ".." ++ path ++ if locals then " .." else ""
  | .literal token => ".." ++ token

private def Supply.extend? (a b : Supply) : Option Supply :=
  match a, b with
  | .fields p _, .scope | .scope, .fields p _ => some (.fields p true)
  | .fields p _, .fields q _ => if p == q then some a else none
  | _, _ => if a == b then some a else none

/-- Try a scalar literal or a named place, including a converted field.
    Only rechecking the enclosing procedure can authorize the edit. -/
private def inputSource? (e : Surface.Expr) (name : String) : Option Supply := do
  if let .boolean _ b := e then return .literal (toString b)
  let (sign,atom) := match e with
    | .unary { text := "-", .. } v => ("-",v)
    | _ => ("",e)
  if let .literal token _ := atom then return .literal (sign ++ token.text)
  if let .name t := atom then
    if t.isDecimal then return .literal (sign ++ t.text)
  let arg := match e with | .call _ #[value] => value | _ => e
  let (.name root,tail) := Surface.Frame.fieldPath arg | none
  let path := root.text :: tail
  guard (path.getLast? == some name)
  if tail.isEmpty then return .scope
  return .fields (".".intercalate path.dropLast) false

/-- The same ranges can supply call inputs and tuples of local results. -/
private abbrev Operand := Nat × Nat × Surface.Expr

private def located (parse : Surface.Parse Surface.Expr) : Surface.Parse Operand := do
  let first ← Surface.peek
  let arg ← parse
  let c ← get
  let last := c.tokens[c.pos-1]!
  return (first.column - 1, last.column - 1 + last.text.length, arg)

private def bestRange? (args : Array Operand) (names : List String) (call : Bool) : Option RangeEdit := do
  guard (!args.any (fun (_,_,e) => Surface.Frame.rangeArgument e))
  let mut run : Option (Nat × Supply) := none
  let mut best := none
  let mut saved := 0
  for ((start,stop,arg),name) in args.toList.zip names do
    let some source := inputSource? arg name | run := none; continue
    if !call && source == .scope then run := none; continue
    let prior := run.bind fun (begin_,last) => (last.extend? source).map (begin_,·)
    let (begin_,joined) := prior.getD (start,source)
    run := some (begin_,joined)
    let convertedField := !call && (arg matches .call ..) && (source matches .fields ..)
    unless prior.isSome || convertedField do continue
    let text := joined.spelling
    let gain := stop - begin_ - text.length
    if gain > saved then
      best := some {start := begin_, stop, text}
      saved := gain
  best

private def inputRange? (tokens : Array Surface.Token) (callee : Proc) : Option RangeEdit := do
  let left ← tokens.findIdx? (·.text == "(")
  let parser := Surface.Parser.arguments (located (Surface.Parser.argument true))
  let (args,_) ← (parser.finish {path:="",tokens,pos:=left+1,logicalFrame:=true}).toOption
  let fields := (callee.args.filter (·.live)).map (·.name)
  guard (args.size == fields.length || args.size + 1 == fields.length)
  bestRange? args (fields.drop (fields.length - args.size)) true

/-- A tuple uses the names on its left. Results at either exit can
    always share literals, even if a physical slot has several roles. -/
private def tupleRange? (tokens : Array Surface.Token) : Option RangeEdit := do
  let leaves := ["return","fail"].contains (← tokens[0]?).text
  let head ← if leaves then some 0 else tokens.findIdx? fun t => t.text == "=" || t.text == ":="
  let parser := Surface.Parser.commaList (located Surface.Frame.resultOperand)
  let (values,_) ← (parser.finish {path:="",tokens,pos:=head+1,logicalFrame:=true}).toOption
  let names := if leaves then List.replicate values.size "" else
    ((tokens.extract 0 head).toList.map (·.text)).filter (· != ",")
  guard (values.size == names.length)
  bestRange? values names false

/-- On a line with a total integer conversion, try an innermost
    application to a single place. Admission resolves type aliases. -/
private def bareRead? (row : String) (ts : Array Surface.Token) : Option RangeEdit := do
  let mut left? := none
  for i in [1:ts.size] do
    let t := ts[i]!
    if t.text == "(" then left? := some i
    if t.text != ")" then continue
    let some j := left? | continue
    left? := none
    let name := ts[j-1]!
    unless Identifier.valid name.text do continue
    let start := ts[j]!.column
    let path := ((row.drop start).take (t.column - 1 - start)).trim
    if (path.splitOn ".").all (fun n => Identifier.valid n) then
      return ⟨name.column-1, t.column, path⟩
  none

/-- Keep token columns relative to the authored line. For an inline
    body, the signature can have its own parentheses. -/
private def inputLine? (sources : Source.Texts) (header location : String) :
    Option (String × Array Surface.Token) := do
  let (file,line) ← sourceLine? location
  let (origin,head) ← sourceLine? header
  guard (origin == file && head ≤ line)
  let src ← sources.lookup file
  let rows := Source.Rows.all src
  let h ← rows[head-1]?
  guard (Source.Bodies.logicalHead h.slice && line ≤ (Source.Rows.endIndented src h.after).number)
  let row := (← rows[line-1]?).slice.toString
  let tokens ← (Surface.lexFrame "" row line).toOption
  if head == line then
    let eq ← tokens.findIdx? (·.text == "=")
    return (row, tokens.extract (eq+1) tokens.size)
  return (row,tokens)

private def Point.proposal? (site : Point) (sources : Source.Texts) (p : Checked) :
    Option (RangeEdit × String) := do
  let q := site.original
  let (row,tokens) ← inputLine? sources q.decl.location site.location
  let atLine ← (q.filterMapReachable fun op pc =>
    if q.decl.body[pc]!.location == site.location then some op else none).toOption
  let forward := do
    let [target] := atLine.filterMap Correspondence.Link.target | none
    inputRange? tokens (← p.findProc? target).decl
  let edit ← forward <|> tupleRange? tokens <|> do
    guard (atLine.any fun op => op matches .step (.scalar _ (.integer ⟨.bits,_,_⟩ ..)) ..)
    bareRead? row tokens
  guard (!p.procs.any fun r => r.decl.name != q.decl.name && r.decl.body.any (·.location == site.location))
  return (edit,row.take edit.start ++ edit.text ++ row.drop edit.stop)

/-- Admission alone cannot show that the edit preserves arithmetic width,
    argument order, projected loans or exits. Compare the checked bodies. -/
def Point.shorten [Monad m] (site : Point) (sources : Source.Texts) (p : Checked)
    (admit : String → m (Result Checked)) : m Point := do
  let some (edit,line) := site.proposal? sources p | return site
  let .ok next ← admit line | return site
  let .ok (true,row) := site.accepted line next | return site
  let shorter := object [("start",encode edit.start),("stop",encode edit.stop),
    ("text",encode edit.text),("trial",row)]
  return {site with fields := ("shorter",shorter) :: site.fields}

def atSite (files : Source.Files) (p : Checked) (name selector : String)
    (trials : List String) (shorten := false) : Result Value := do
  let sources := files.sourceTexts
  let site ← point sources p name selector
  let admit : String → Result Checked := fun line => do
    let (path,changed) ← replaceLine sources site.location line
    let texts := files.texts.map fun (f,t) => (f, if f == path then changed else t)
    let input : Source.Files := {texts, dependencies := files.dependencies, lexicalTexts := files.lexicalTexts.insert path changed}
    fromFiles (← input.restore files.surfaceCaptures.toList.toArray)
  let site := if shorten then Id.run (site.shorten sources p admit) else site
  return site.report (trials.map fun line => site.trial line (admit line))

def command (args : List String) : IO UInt32 := do
  let file :: name :: selector :: flags := args | IO.eprintln usage; return 2
  let some (shorten, trials) := options? flags | IO.eprintln usage; return 2
  try
    let files := (← CommandSource.capture file).files
    let program ← IO.ofExcept (fromFiles files)
    IO.println (← IO.ofExcept (atSite files program name selector trials shorten)).compress
    return 0
  catch err => IO.eprintln (toString err); return 1

end Vive.Compiler.Inspect
