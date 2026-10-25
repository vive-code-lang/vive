import Vive.Functions
import Vive.System

/-! Source locations and name resolution stay in the frontend. Execution and
    acceptance use the same program representation as the core checker. -/
namespace Vive.Frontend

abbrev Result := Except String

structure Line where
  number : Nat
  words : List String
  deriving Inhabited, Repr

private def problem (ln : Line) (message : String) : Result α :=
  .error s!"line {ln.number}: {message}"

private def lines (source : String) : List Line :=
  ((source.splitOn "\n").zipIdx 1).filterMap fun (text, n) =>
    let code := (text.splitOn "#").head!
    let tokens := (code.replace "(" " ( ").replace ")" " ) "
    let ws := (tokens.split Char.isWhitespace).filter (· != "")
    if ws.isEmpty then none else some ⟨n, ws⟩

structure Procedure where
  header : Line
  name : String
  signature : List String
  cold : Bool := false
  labels : List (String × Nat) := []
  body : Array Line := #[]
  deriving Inhabited, Repr

structure Document where
  language : String := "system"
  procs : Array Procedure := #[]
  deriving Inhabited, Repr

private def inProc (p : Procedure) (ln : Line) (atPC : Nat) : String :=
  let scope := p.labels.reverse.find? (fun (_, pc) => pc ≤ atPC)
  let block := scope.map Prod.fst |>.getD "entry"
  s!"line {ln.number}: {p.name}/{block}: {String.intercalate " " ln.words}"

private def identifier (name : String) : Result String := do
  let first :: rest := name.toList | throw "expected a name"
  unless (first.isAlpha || first == '_') &&
      rest.all (fun c => c.isAlphanum || c == '_' || c == '-') do
    throw s!"invalid name '{name}'; a name must start with a letter or underscore"
  return name

private def addStatement (p : Procedure) (ln : Line) : Result Procedure := do
  let first := ln.words.head!
  if first.endsWith ":" then
    let name ← (identifier (first.dropRight 1)).mapError (fun e => s!"line {ln.number}: {e}")
    if p.labels.any (fun l => l.1 == name) then
      problem ln s!"duplicate label '{name}' in {p.name}"
    let p := { p with labels := p.labels ++ [(name, p.body.size)] }
    let rest := ln.words.tail!
    if rest.isEmpty then return p
    return { p with body := p.body.push { ln with words := rest } }
  return { p with body := p.body.push ln }

def parse (source : String) : Result Document := do
  let (language, statements) := match lines source with
    | ⟨_, ["language", lang]⟩ :: rest => (lang, rest)
    | rest => ("system", rest)
  let mut program : Document := { language }
  let mut current : Option Procedure := none
  for ln in statements do
    if let some p := current then
      if ln.words == ["end"] then
        if p.body.isEmpty then problem ln s!"empty procedure {p.name}"
        if p.labels.any (fun l => l.2 ≥ p.body.size) then
          problem ln s!"label without an instruction at end of {p.name}"
        program := { program with procs := program.procs.push p }
        current := none
      else
        current := some (← addStatement p ln)
    else
      match ln.words with
      | "proc" :: rawName :: sig =>
        let name ← (identifier rawName).mapError (fun e => s!"line {ln.number}: {e}")
        if program.procs.any (·.name == name) then problem ln s!"duplicate procedure '{name}'"
        let (cold, signature) := match sig with
          | "cold" :: rest => (true, rest)
          | _ => (false, sig)
        current := some { header := ln, name, signature, cold }
      | _ => problem ln "expected procedure declaration"
  if let some p := current then problem p.header s!"procedure '{p.name}' has no 'end'"
  if program.procs.isEmpty then throw "no procedures"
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
  return ⟨← wordList entry, ← wordList success, ← wordList failure⟩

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

private def kind : String → Result System.Kind
  | "vacant" => .ok .vacant
  | "word" => .ok .word
  | "owner" => .ok .owner
  | other => .error s!"unknown slot type '{other}'"

private def binding (token : String) : Result (String × System.Kind) := do
  match token.splitOn ":" with
  | [name] => return (← identifier name, .vacant)
  | [name, tag] => return (← identifier name, ← kind tag)
  | _ => throw s!"expected a name or 'name:type', found '{token}'"

def bindings (tokens : List String) : Result (List (String × System.Kind)) := do
  let pairs ← tokens.mapM binding
  unless (pairs.map Prod.fst).Nodup do throw "a slot is declared twice"
  return pairs

def exitContext (locals tokens : List String) : Result System.Ctx := do
  let results ← bindings tokens
  for (name, _) in results do
    discard <| nameIndex "result slot" name locals
  return locals.map fun x => (results.lookup x).getD .vacant

private def arg (names : List String) (token : String) : Result System.Arg := do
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
  let value := arg locals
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
  let entry := inputs.map Prod.snd
  let exit := fun xs => if xs == ["="] then pure entry else exitContext locals xs
  return ⟨locals, entry, (← exit names.success, ← exit names.failure)⟩

/-- Primitive packages supply the operations and frame syntax. Procedures,
    names, control flow, inference, and acceptance stay shared. -/
structure Dialect (T Op Cut : Type) where
  name : String
  rules : Language.Rules T Op Cut
  signature : SignatureNames → Result (Signature T)
  primitive : List String → List String → Result Op
  cut : List String → List String → Result Cut

def systemDialect : Dialect System.Ctx System.Op Nat :=
  ⟨"system", System.rules, systemSignature, systemPrimitive, systemCut⟩

private def instruction (d : Dialect T Op Cut) (procs locals : List String)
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
      let args := locals.take target.locals.length
      return .call (← d.cut locals (if args.isEmpty then ["-"] else args)) id t.yes t.no
    | "call" :: name :: "with" :: args =>
      return .call (← d.cut locals args) (← callee name) t.yes t.no
    | "fork" :: left :: right :: "with" :: args =>
      return .fork (← d.cut locals args) (← callee left) (← callee right) t.yes t.no
    | _ => return .prim (← d.primitive locals t.args) t.yes t.no

private def header (d : Dialect T Op Cut) (p : Procedure) : Result (Signature T) :=
  ((signatureNames p).bind d.signature).mapError fun e => s!"line {p.header.number}: {p.name}: {e}"

private def dispatchTable [DecidableEq T] (d : Dialect T Op Cut) (names : List String)
    (signatures : Array (Signature T)) (locals : List String) (p : Procedure)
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
  discard <| nameIndex "tag slot" tag locals
  let ids ← targets.mapM fun name => nameIndex "procedure" name names
  let first :: _ := ids | throw "dispatch needs at least one target"
  let some sig := signatures[first]? | throw "missing dispatch signature"
  unless ids.all (fun id => signatures[id]?.any fun f =>
    decide (f.entry = sig.entry ∧ f.exits = sig.exits)) do
      throw "dispatch targets must have the same input and output slot types"
  let tests ← (List.range ids.length).mapM fun i => d.primitive locals ["eq", tag, toString i]
  let firstTest :: _ := tests | throw "dispatch needs a tag comparison"
  return Functions.lower (fun i => tests[i]?.getD firstTest) mode invalid 0 start ids

private structure Located (T Op Cut : Type) where
  proc : Elaborate.SourceProc T Op Cut
  origins : Array Nat

/-- Appended dispatch tables leave all user labels at their original positions.
    Every emitted arm retains the source call site for diagnostics. -/
private def lowerProc [DecidableEq T] (d : Dialect T Op Cut) (names : List String)
    (signatures : Array (Signature T)) (sig : Signature T) (p : Procedure) :
    Result (Located T Op Cut) := do
  let mut code := #[]
  let mut tables := #[]
  let mut extraOrigins := #[]
  for (ln, pc) in p.body.toList.zipIdx do
    let atLine (e : String) := s!"{inProc p ln pc}: {e}"
    if ["dispatch", "taildispatch"].contains ln.words.head! then
      let start := p.body.size + tables.size
      let table ← (dispatchTable d names signatures sig.locals p start ln.words).mapError atLine
      code := code.push (.jump start)
      tables := tables ++ table.toArray
      extraOrigins := extraOrigins ++ Array.replicate table.length pc
    else
      code := code.push (← (instruction d names sig.locals signatures p pc ln).mapError atLine)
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
  return s!"line {p.header.number}: {p.name}: {err.reason}"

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
  names : List String
  cold : Array Bool
  image : Language.Image Op Cut
  core : Language.Program T Op Cut
  admitted : Language.check rules core = true
  sameInstructions : Language.erase core = image

/-- The parser resolves names and selects instructions. Inference returns an
    annotated graph only after the authoritative language checker accepts it. -/
def compileWith [DecidableEq T] (d : Dialect T Op Cut) (doc : Document) : Result (Compiled d.rules) := do
  unless doc.language == d.name do throw s!"expected language {d.name}, found {doc.language}"
  let names := doc.procs.toList.map Procedure.name
  let signatures ← doc.procs.mapM (header d)
  let located ← (doc.procs.zip signatures).mapM fun (p, sig) => lowerProc d names signatures sig p
  let sourceProcs := located.toList.map Located.proc
  let sites := located.map Located.origins
  match found : Elaborate.infer d.rules sourceProcs with
  | .error e => throw (diagnostic doc sites e)
  | .ok core =>
    requireEdges d.rules doc sites core
    return ⟨names, doc.procs.map Procedure.cold, sourceProcs.map Elaborate.SourceProc.blocks, core,
      Elaborate.infer_checked _ _ found, Elaborate.infer_erases _ _ found⟩

abbrev Checked := Compiled System.rules

def compile (source : String) : Result Checked := do
  compileWith systemDialect (← parse source)

/-- A library may return an owner. At the CLI boundary no caller exists to
    receive one, so either exit has to discharge or transfer every owner. -/
structure Executable (p : Checked) where
  mainId : Nat
  decl : Language.Proc System.Ctx System.Op Nat
  lookup : p.core[mainId]? = some decl
  startsVacant : ∀ k ∈ decl.entry, k = .vacant
  closesOwners : ∀ b, System.Kind.owner ∉ Language.pick decl.exits b

def checkExecutable (p : Checked) : Result (Executable p) := do
  let some mainId := p.names.findIdx? (· == "main") | throw "an executable requires a 'main' procedure"
  match lookup : p.core[mainId]? with
  | none => throw "missing entry procedure"
  | some decl =>
    if empty : ∀ k ∈ decl.entry, k = .vacant then
      if closed : System.Kind.owner ∉ decl.exits.1 ∧ System.Kind.owner ∉ decl.exits.2 then
        return ⟨mainId, decl, lookup, empty, by
          intro b; cases b
          · exact closed.2
          · exact closed.1⟩
      else throw "main must discharge every owner on both exits; a library caller can receive an owner"
    else throw "an executable requires main to start with vacant slots"

end Vive.Frontend
