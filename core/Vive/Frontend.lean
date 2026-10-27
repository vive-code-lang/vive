import Vive.FrameSyntax
import Vive.Functions
import Vive.Std.Manifest
import Vive.System

/-! Source locations and name resolution stay in the frontend. Execution and
    acceptance use the same program representation as the core checker. -/
namespace Vive.Frontend

open Vive.Std (Library)

abbrev Result := Except String

structure Line where
  number : Nat
  words : List String
  file : Option String := none
  deriving Inhabited, Repr

private def Line.location (ln : Line) := (ln.file.map (· ++ ": ") |>.getD "") ++ s!"line {ln.number}"

private def problem (ln : Line) (message : String) : Result α :=
  .error s!"{ln.location}: {message}"

private def lines (source : String) (file : Option String) : List Line :=
  ((source.splitOn "\n").zipIdx 1).filterMap fun (text, n) =>
    let code := (text.splitOn "#").head!
    let tokens := (code.replace "(" " ( ").replace ")" " ) "
    let ws := (tokens.split Char.isWhitespace).filter (· != "")
    if ws.isEmpty then none else some ⟨n, ws, file⟩

structure Procedure where
  header : Line
  name : String
  signature : List String
  cold : Bool := false
  isPrivate : Bool := false
  imports : List Library := []
  labels : List (String × Nat) := []
  body : Array Line := #[]
  deriving Inhabited, Repr

structure Document where
  dependencies : Array String := #[]
  procs : Array Procedure := #[]
  frames : Array FrameSyntax.Frame := #[]
  deriving Inhabited, Repr

private def inProc (p : Procedure) (ln : Line) (atPC : Nat) : String :=
  let scope := p.labels.reverse.find? (fun (_, pc) => pc ≤ atPC)
  let block := scope.map Prod.fst |>.getD "entry"
  s!"{ln.location}: {p.name}/{block}: {String.intercalate " " ln.words}"

private def addStatement (p : Procedure) (ln : Line) : Result Procedure := do
  let first := ln.words.head!
  if first.endsWith ":" then
    let name ← (SourceSlots.identifier (first.dropRight 1)).mapError (fun e => s!"{ln.location}: {e}")
    if p.labels.any (fun l => l.1 == name) then
      problem ln s!"duplicate label '{name}' in {p.name}"
    let p := { p with labels := p.labels ++ [(name, p.body.size)] }
    let rest := ln.words.tail!
    if rest.isEmpty then return p
    return { p with body := p.body.push { ln with words := rest } }
  return { p with body := p.body.push ln }

def parse (source : String) (file : Option String := none) : Result Document := do
  let mut program : Document := {}
  let mut imports : List Library := []
  let mut current : Option Procedure := none
  let mut frame : Option FrameSyntax.Frame := none
  for ln in lines source file do
    if let some f := frame then
      if ln.words == ["end"] then
        program := { program with frames := program.frames.push f }
        frame := none
      else
        frame := some (← (FrameSyntax.clause f ln.words).mapError fun e => s!"{ln.location}: {e}")
    else if let some p := current then
      if ln.words == ["end"] then
        if p.body.isEmpty then problem ln s!"empty procedure {p.name}"
        if p.labels.any (fun l => l.2 ≥ p.body.size) then
          problem ln s!"label without an instruction at end of {p.name}"
        program := { program with procs := program.procs.push p }
        current := none
      else
        current := some (← addStatement p ln)
    else
      let (isPrivate, decl) := match ln.words with
        | "private" :: "proc" :: rest => (true, "proc" :: rest)
        | ws => (false, ws)
      match decl with
      | "frame" :: name :: fields =>
        frame := some (← (FrameSyntax.declare (file.getD "") name fields).mapError fun e => s!"{ln.location}: {e}")
      | ["import", name] =>
        unless program.procs.isEmpty && program.frames.isEmpty do problem ln "imports must precede declarations"
        if name.endsWith ".vive" || name.contains '/' then
          program := { program with dependencies := program.dependencies.push name }
        else
          let lib ← (Library.resolve name).mapError (fun e => s!"{ln.location}: {e}")
          imports := lib :: imports
      | "proc" :: rawName :: sig =>
        let name ← (SourceSlots.identifier rawName).mapError (fun e => s!"{ln.location}: {e}")
        let (cold, signature) := match sig with
          | "cold" :: rest => (true, rest)
          | _ => (false, sig)
        current := some { header := ln, name, signature, imports, cold, isPrivate }
      | _ => problem ln "expected an import, frame, or procedure declaration"
  if let some p := current then problem p.header s!"procedure '{p.name}' has no 'end'"
  if let some f := frame then throw s!"frame {f.name} has no end"
  return program

def nameIndex (kind name : String) (names : List String) : Result Nat :=
  (names.findIdx? (· == name)).elim (.error s!"unknown {kind} '{name}'") .ok

private def destination (p : Procedure) (name : String) : Result Nat :=
  ((p.labels.lookup name)).elim (.error s!"unknown label '{name}'") .ok

private def splitAtWord (marker : String) (words : List String) :
    Result (List String × List String) := do
  let (left, rest) := words.span (· != marker)
  let _ :: right := rest | throw s!"expected '{marker}'"
  return (left, right)

def wordList (words : List String) : Result (List String) :=
  match words with
  | ["-"] => .ok []
  | [] => .error "expected slot names or '-'"
  | names => .ok names

structure SignatureNames where
  entry : List String
  success : List String
  failure : List String

private def signatureNames (p : Procedure) : Result SignatureNames := do
  let "in" :: words := p.signature | throw "expected 'in <slots> ok <slots> err <slots>'"
  let (entry, rest) ← splitAtWord "ok" words
  let (success, failure) ← splitAtWord "err" rest
  let entry ← wordList entry
  let exit := fun ws => if ws == ["="] then pure entry else wordList ws
  return ⟨entry, ← exit success, ← exit failure⟩

private def nextPC (p : Procedure) (pc : Nat) : Result Nat :=
  if pc + 1 < p.body.size then .ok (pc + 1)
  else .error "the final instruction needs an explicit successor or return"

private structure Transfer where
  args : List String
  yes : Nat
  no : Nat

private def transfer (p : Procedure) (pc : Nat) (words : List String) : Result Transfer := do
  let (args, rest) := words.span (fun w => w != "->" && w != "else")
  match rest with
  | ["->", yes, no] => return ⟨args, ← destination p yes, ← destination p no⟩
  | ["else", no] => return ⟨args, ← nextPC p pc, ← destination p no⟩
  | [] =>
    let next ← nextPC p pc
    return ⟨args, next, next⟩
  | _ => throw "expected '-> success failure' or 'else failure'"

def bindings (tokens : List String) : Result (List (String × System.Kind)) := do
  let fields ← tokens.mapM SourceSlots.parse
  let pairs := fields.map fun f => (f.name, f.kind)
  unless (pairs.map Prod.fst).Nodup do throw "a slot is declared twice"
  return pairs

def exitContext (locals tokens : List String) : Result System.Ctx := do
  let results ← bindings tokens
  for (name, _) in results do
    discard <| nameIndex "result slot" name locals
  return locals.map fun x => (results.lookup x).getD .vacant

def wordArg (names : List String) (token : String) : Result System.Arg := do
  if let some n := token.toNat? then
    unless n < 2^64 do throw s!"literal '{token}' exceeds a word"
    return .lit n.toUInt64
  return .reg (← nameIndex "slot" token names)

private def natLiteral (token : String) : Result Nat :=
  token.toNat?.elim (.error s!"expected a natural literal, found '{token}'") .ok

private def symbol (expected : String) : List String → Result (List String)
  | t :: rest => if t == expected then .ok rest else .error s!"expected '{expected}', found '{t}'"
  | [] => .error s!"expected '{expected}'"

private def loan : List String → Result (Memory.Loan × List String)
  | "(" :: mode :: lo :: size :: rest => do
    let access ← match mode with
      | "read" => pure Memory.Mode.read | "write" => pure Memory.Mode.write
      | _ => throw "a child view needs read or write access"
    return (⟨⟨0, ← natLiteral lo, ← natLiteral size⟩, access⟩, rest)
  | _ => .error "expected a child view '(read|write start length ...)'"

/-- A scoped view embeds the existing finite loan language. Parentheses mark the
    two children of a sequence or fork. Access indices are relative to their loan. -/
private def readView : Nat → List String → Result (Memory.Program × List String)
  | 0, _ => .error "incomplete view body"
  | _ + 1, "skip" :: rest => .ok (.skip, rest)
  | _ + 1, "load" :: i :: rest => do return (.access ⟨← natLiteral i, .load⟩, rest)
  | _ + 1, "store" :: i :: v :: rest => do
    return (.access ⟨← natLiteral i, .store (← natLiteral v)⟩, rest)
  | n + 1, "seq" :: tokens => do
    let (left, afterLeft) ← readView n (← symbol "(" tokens)
    let (right, afterRight) ← readView n (← symbol "(" (← symbol ")" afterLeft))
    return (.seq left right, ← symbol ")" afterRight)
  | n + 1, "fork" :: tokens => do
    let (a, inLeft) ← loan tokens
    let (left, afterLeft) ← readView n inLeft
    let (b, inRight) ← loan (← symbol ")" afterLeft)
    let (right, afterRight) ← readView n inRight
    return (.fork a left b right, ← symbol ")" afterRight)
  | _, _ => .error "expected skip, load, store, seq, or fork in a view"

def systemPrimitive (locals : List String) (words : List String) : Result System.Op := do
  let slot := fun s => nameIndex "slot" s locals
  let value := wordArg locals
  match words with
  | ["set", dst, a] => return .set (← slot dst) (← value a)
  | ["add", dst, a, b] => return .bin .add (← slot dst) (← value a) (← value b)
  | ["sub", dst, a, b] => return .bin .sub (← slot dst) (← value a) (← value b)
  | ["mul", dst, a, b] => return .bin .mul (← slot dst) (← value a) (← value b)
  | ["and", dst, a, b] => return .bin .band (← slot dst) (← value a) (← value b)
  | ["xor", dst, a, b] => return .bin .bxor (← slot dst) (← value a) (← value b)
  | ["ctz", dst, a] => return .ctz (← slot dst) (← value a)
  | ["shl", dst, a, b] => return .bin .shl (← slot dst) (← value a) (← value b)
  | ["shr", dst, a, b] => return .bin .shr (← slot dst) (← value a) (← value b)
  | ["eq", a, b] => return .test .eq (← value a) (← value b)
  | ["lt", a, b] => return .test .lt (← value a) (← value b)
  | ["le", a, b] => return .test .le (← value a) (← value b)
  | ["grow", owner, n] => return .grow (← slot owner) (← value n)
  | ["alloc", dst, n] => return .allocate (← slot dst) (← value n)
  | ["load", dst, owner, idx] => return .load (← slot dst) (← slot owner) (← value idx)
  | ["copy", dst, d, src, s, n] =>
    return .copy (← slot dst) (← value d) (← slot src) (← value s) (← value n)
  | ["store", owner, idx, v] => return .store (← slot owner) (← value idx) (← value v)
  | ["move", src, dst] => return .move (← slot src) (← slot dst)
  | ["release", owner] => return .release (← slot owner)
  | ["clear", src] => return .clear (← slot src)
  | ["cleanup"] => return .cleanup
  | ["save", backing, v] => return .save (← slot backing) (← value v)
  | ["restore", dst, backing] => return .restore (← slot dst) (← slot backing)
  | "views" :: owner :: tokens =>
    let (body, rest) ← readView tokens.length tokens
    unless rest.isEmpty do throw s!"unexpected text after view: {String.intercalate " " rest}"
    return .views (← slot owner) body
  | _ => throw s!"unknown instruction or wrong operands: '{String.intercalate " " words}'"

def systemCut (locals args : List String) : Result Nat := do
  let names ← wordList args
  unless locals.take names.length == names do
    throw s!"the split takes a prefix of this frame ({String.intercalate " " locals})"
  return names.length

structure Signature (T : Type) where
  locals : List String
  entry : T
  exits : T × T

def systemSignature (names : SignatureNames) : Result (Signature System.Ctx) := do
  let inputs ← bindings names.entry
  let locals := inputs.map Prod.fst
  return ⟨locals, inputs.map Prod.snd, (← exitContext locals names.success, ← exitContext locals names.failure)⟩

/-- The resolver supplies primitive names and frame syntax to the shared
    procedure elaborator. -/
structure Resolver (T Op Cut : Type) where
  signature : SignatureNames → Result (Signature T)
  primitive : List String → List String → Result Op
  cut : List String → List String → Result Cut
  callCut : T → Cut
  slotCount : Cut → Nat

private def instruction (d : Resolver T Op Cut) (procs locals visible : List String)
    (signatures : Array (Signature T)) (p : Procedure) (pc : Nat) (ln : Line) : Result (Language.Instr Op Cut) := do
  let callee := fun n => nameIndex "procedure" n procs
  match ln.words with
  | ["return", "ok"] => return .ret true
  | ["return", "err"] => return .ret false
  | ["jump", target] => return .jump (← destination p target)
  | ["branch", yes, no] => return .branch (← destination p yes) (← destination p no)
  | ["tail", name] => return .tail (← callee name)
  | ws =>
    let t ← transfer p pc ws
    match t.args with
    | ["call", name] =>
      let id ← callee name
      let some target := signatures[id]? | throw "missing call signature"
      return .call (d.callCut target.entry) id t.yes t.no
    | "call" :: name :: "with" :: args =>
      return .call (← d.cut locals args) (← callee name) t.yes t.no
    | "fork" :: left :: right :: "with" :: args =>
      return .fork (← d.cut locals args) (← callee left) (← callee right) t.yes t.no
    | _ => return .prim (← d.primitive visible t.args) t.yes t.no

/-- Resolve a library's storage signature once. Primitive resolution gets the
    visible field names; the ownership checker gets every physical slot. -/
private def header (d : Resolver T Op Cut) (frames : List FrameSyntax.Frame) (p : Procedure) :
    Result (Signature T × FrameCalls.Proc) := do
  let prepare := do
    let names ← signatureNames p
    let input ← FrameSyntax.entry frames names.entry
    let sym : FrameCalls.Proc := ⟨p.name, p.header.file.getD "", p.isPrivate, input.slots⟩
    let yes ← FrameSyntax.exitTokens frames sym names.success
    let no ← FrameSyntax.exitTokens frames sym names.failure
    return (← d.signature ⟨input.tokens, yes, no⟩, sym)
  prepare.mapError fun e => s!"{p.header.location}: {p.name}: {e}"

private def dispatchTable [DecidableEq T] (d : Resolver T Op Cut) (names : List String)
    (signatures : Array (Signature T)) (locals visible : List String) (p : Procedure)
    (start : Nat) (words : List String) : Result (List (Language.Instr Op Cut)) := do
  let (tag, targets, mode, invalid) ← match words with
    | "taildispatch" :: tag :: "in" :: rest => do
      let (targets, labels) ← splitAtWord "->" rest
      let [bad] := labels | throw "taildispatch needs '-> invalid_tag'"
      pure (tag, targets, Functions.Mode.tail, ← destination p bad)
    | "dispatch" :: tag :: "in" :: rest => do
      let (targets, framed) ← splitAtWord "with" rest
      let (args, labels) ← splitAtWord "->" framed
      let (yes, no, invalid) ← match labels with
        | [yes, no] => pure (yes, no, no)
        | [yes, no, invalid] => pure (yes, no, invalid)
        | _ => throw "dispatch needs '-> success failure [invalid_tag]'"
      pure (tag, targets, .call (← d.cut locals args) (← destination p yes) (← destination p no),
        ← destination p invalid)
    | _ => throw "expected dispatch '<tag> in <target names>'"
  discard <| nameIndex "slot" tag visible
  let ids ← targets.mapM fun name => nameIndex "procedure" name names
  let first :: _ := ids | throw "dispatch needs at least one target"
  let some sig := signatures[first]? | throw "missing dispatch signature"
  unless ids.all (fun id => signatures[id]?.any fun f =>
    decide (f.entry = sig.entry ∧ f.exits = sig.exits)) do
      throw "dispatch targets must have the same input and output slot types"
  let tests ← (List.range ids.length).mapM fun i => d.primitive visible ["eq", tag, toString i]
  let firstTest :: _ := tests | throw "dispatch needs a tag comparison"
  return Functions.lower (fun i => tests[i]?.getD firstTest) mode invalid 0 start ids

private structure Located (T Op Cut : Type) where
  proc : Elaborate.SourceProc T Op Cut
  origins : Array Nat

/-- Appended dispatch tables leave all user labels at their original positions.
    Every emitted arm retains the source call site for diagnostics. -/
private def lowerProc [DecidableEq T] (d : Resolver T Op Cut) (names : List String)
    (signatures : Array (Signature T)) (sig : Signature T) (p : Procedure)
    (frames : List FrameSyntax.Frame) (owners : List (String × String))
    (symbols : Array FrameCalls.Proc) (sym : FrameCalls.Proc) : Result (Located T Op Cut) := do
  let visible := FrameSyntax.visible frames sym
  let d := {d with cut := fun locals args => do d.cut locals (← FrameSyntax.cutTokens frames args)}
  let check := FrameCalls.check owners symbols sym d.slotCount
  let mut code := #[]
  let mut tables := #[]
  let mut extraOrigins := #[]
  for (ln, pc) in p.body.toList.zipIdx do
    let atLine (e : String) := s!"{inProc p ln pc}: {e}"
    if ["dispatch", "taildispatch"].contains ln.words.head! then
      let start := p.body.size + tables.size
      let table ← (dispatchTable d names signatures sig.locals visible p start ln.words).mapError atLine
      for ins in table do (check ins).mapError atLine
      code := code.push (.jump start)
      tables := tables ++ table.toArray
      extraOrigins := extraOrigins ++ Array.replicate table.length pc
    else
      let ins ← (instruction d names sig.locals visible signatures p pc ln).mapError atLine
      (check ins).mapError atLine
      code := code.push ins
  return ⟨⟨sig.entry, sig.exits, (code ++ tables).toList⟩, (Array.range p.body.size) ++ extraOrigins⟩

private def diagnostic (doc : Document) (sites : Array (Array Nat)) (err : Elaborate.Error) : String := Id.run do
  let some p := doc.procs[err.proc]? | return err.reason
  if let some emitted := err.block then
    if let some pc := sites[err.proc]?.bind (·[emitted]?) then
      if let some ln := p.body[pc]? then
        let reason := if err.primitive then
          match ln.words with
          | ["release", slot] => s!"cannot release '{slot}': the slot does not hold an owner here"
          | "views" :: _ => "views need a live owner, valid subranges, and compatible sibling permissions"
          | _ => err.reason
        else err.reason
        return s!"{inProc p ln pc}: {reason}"
  return s!"{p.header.location}: {p.name}: {err.reason}"

/-- Omitting the failure edge is sugar for an infallible instruction. The
    primitive rule determines which outcomes are possible in this block. -/
private def requireEdges (rules : Language.Rules T Op Cut) (doc : Document)
    (sites : Array (Array Nat)) (core : Language.Program T Op Cut) : Result Unit := do
  for ((p, f), origins) in (doc.procs.toList.zip core).zip sites.toList do
    for ((ctx, ins), pc) in f.blocks.zip origins.toList do
      let ln := p.body[pc]!
      let two := match ins with
        | .prim op _ _ => (rules.prim op ctx).any fun (yes,no) => yes.isSome && no.isSome
        | .call .. | .fork .. => true
        | _ => false
      if two && !ln.words.contains "else" && !ln.words.contains "->" then
        throw s!"{inProc p ln pc}: two outcomes are possible; write 'else label' or '-> yes no'"

structure Compiled (rules : Language.Rules T Op Cut) where
  symbols : Array FrameCalls.Proc
  cold : Array Bool
  image : Language.Image Op Cut
  core : Language.Program T Op Cut
  admitted : Language.check rules core = true
  sameInstructions : Language.erase core = image

def Compiled.names (p : Compiled rules) : List String := p.symbols.toList.map (·.name)

/-- A host can initialize vacant scratch but cannot forge a library receiver
    or project a private field through the raw argument/result registers. -/
def Compiled.checkHostEntry (p : Compiled rules) (id rawSlots : Nat) : Result Unit := do
  let some sym := p.symbols[id]? | throw "missing entry procedure"
  if sym.isPrivate then throw s!"private procedure '{sym.name}' is not a host entry"
  if (sym.slots.take rawSlots).any (·.brand.isSome) then
    throw s!"'{sym.name}': host arguments and results must be raw slots; wrap the frame in a public procedure"

/-- The parser resolves names and selects instructions. Inference returns an
    annotated graph only after the authoritative language checker accepts it. -/
def elaborate [DecidableEq T] (rules : Language.Rules T Op Cut) (resolve : List Library → Resolver T Op Cut)
    (doc : Document) : Result (Compiled rules) := do
  if let some path := doc.dependencies[0]? then throw s!"unresolved file import '{path}'; use the file loader"
  if doc.procs.isEmpty then throw "no procedures"
  let mut seen : _root_.Std.HashSet String := {}
  for p in doc.procs do
    if seen.contains p.name then problem p.header s!"duplicate procedure '{p.name}'"
    seen := seen.insert p.name
  let frames := doc.frames.toList
  let mut owners := []
  for f in frames do
    f.checkLayouts.mapError fun e => if f.origin.isEmpty then e else s!"{f.origin}: {e}"
    if (owners.lookup f.name).isSome then throw s!"duplicate frame '{f.name}'"
    owners := (f.name, f.origin) :: owners
  let names := doc.procs.toList.map Procedure.name
  let headers ← doc.procs.mapM fun p => header (resolve p.imports) frames p
  let signatures := headers.map Prod.fst
  let symbols := headers.map Prod.snd
  let located ← (doc.procs.zip headers).mapM fun (p, sig, sym) =>
    lowerProc (resolve p.imports) names signatures sig p frames owners symbols sym
  let sourceProcs := located.toList.map Located.proc
  let sites := located.map Located.origins
  match found : Elaborate.infer rules sourceProcs with
  | .error e => throw (diagnostic doc sites e)
  | .ok core =>
    requireEdges rules doc sites core
    return ⟨symbols, doc.procs.map Procedure.cold, sourceProcs.map Elaborate.SourceProc.blocks, core,
      Elaborate.infer_checked _ _ found, Elaborate.infer_erases _ _ found⟩

abbrev Checked := Compiled System.rules

/-- A library may return an owner. At the CLI boundary no caller exists to
    receive one, so either exit has to discharge or transfer every owner. -/
structure Executable (p : Checked) where
  mainId : Nat
  decl : Language.Proc System.Ctx System.Op Nat
  lookup : p.core[mainId]? = some decl
  startsVacant : ∀ k ∈ decl.entry, k = .vacant
  closesOwners : ∀ b, System.Kind.owner ∉ Language.pick decl.exits b

end Vive.Frontend
