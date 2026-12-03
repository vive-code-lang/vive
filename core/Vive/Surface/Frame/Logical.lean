-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Header
import Vive.Surface.Frame.Family
import Vive.Surface.Frame.Codes

namespace Vive.Surface.Frame.Logical

/-- Skip delimiters belonging to conditionals nested inside this statement. -/
private def statementBoundary (tokens : Array Token) (words : List String) : Option Nat := Id.run do
  let mut pending := 0
  for i in [1:tokens.size] do
    let word := tokens[i]!.text
    if word == "if" then pending := pending+1
    else if word == "else" && pending != 0 then pending := pending-1
    else if pending == 0 && words.contains word then return some i
  return none

/-- A value-producing arm has the same evaluation and publication rules as
    the corresponding statement in that branch. Tuple destinations are bound
    by the enclosing layout and assigned only in the selected arm. -/
private def conditionalArms (path : String) (tokens assign : Array Token) : Except String (Array Token) := do
  let t := tokens[0]!
  let some yes := statementBoundary tokens ["then"] | failAt path t.toSite "S_SYNTAX" "expected then"
  let some no := statementBoundary tokens ["else"] | failAt path t.toSite "S_SYNTAX" "expected else"
  unless yes < no && no+1 < tokens.size do failAt path t.toSite "S_SYNTAX" "expected two conditional values"
  let arm := fun (a : Array Token) =>
    let a := if assign.any (·.text == ",") && a[0]?.any (·.text == "(") && a.back?.any (·.text == ")")
      then a.extract 1 (a.size-1) else a
    #[t.toSite.token "{"] ++ assign ++ a ++ #[t.toSite.token ";",t.toSite.token "}"]
  return tokens.extract 0 yes ++ arm (tokens.extract (yes+1) no) ++ #[t.toSite.token "else"] ++ arm (tokens.extract (no+1) tokens.size)

/-- Select statically known branches and instantiate literal rows before
    allocating locals or lowering runtime control flow. -/
partial def expandStatic (codes : Codes) (path : String) (tokens : Array Token) : Except String (Array Token) := do
  unless tokens.any (·.text == "static") do return tokens
  let mut result := #[]
  let mut active : List (Nat × Nat) := []
  let mut i := 0
  while i < tokens.size-1 do
    let head := tokens[i]!
    if i == 0 || tokens[i-1]!.line != head.line then
      active := active.dropWhile fun (column,_) => head.column <= column
    let removed := (active.head?.map Prod.snd).getD 0
    if head.text != "static" || !["for","if"].contains tokens[i+1]!.text then
      result := result.push {head with column := head.column-removed}; i := i+1; continue
    let conditional := tokens[i+1]!.text == "if"
    let (family,first,enabled) ← if conditional then do
      let negated := tokens[i+2]!.text == "!"
      let at_ := i + (if negated then 3 else 2)
      let t := tokens[at_]!
      let value ← match t.text with
        | "true" => pure true | "false" => pure false
        | _ => failAt path t.toSite "S_SYNTAX" "static if expects true or false"
      pure (⟨#[],#[]⟩,at_+1,value != negated)
    else do
      let (f,c) ← Pass.finish (familyHeader (some codes)) {path,tokens,pos := i}
      pure (f,c.pos,true)
    if first >= tokens.size-1 || tokens[first]!.column <= head.column || tokens[first]!.line == tokens[first-1]!.line then
      failAt path head.toSite "S_SYNTAX" "expected an indented static body"
    let shift := tokens[first]!.column - head.column
    let mut stop := first
    while stop < tokens.size-1 do
      if (stop == first || tokens[stop-1]!.line != tokens[stop]!.line) && tokens[stop]!.column <= head.column then break
      stop := stop+1
    if conditional then
      if enabled then
        active := (head.column,removed+shift) :: active
        i := first
      else i := stop
      continue
    let template := rowTemplate (tokens.extract first stop)
    for row in family.rows do
      let bindings := Std.HashMap.ofList (family.names.toList.zip row.toList)
      -- A synthetic block scopes each copy, including single-line template bodies.
      result := result.push ({head with column := head.column-removed}.toSite.token "{")
      let rowTokens := template.map fun t =>
        {t with text := bindName bindings t.text, column := t.column-shift-removed}
      let body ← expandStatic codes path (rowTokens.push tokens.back!)
      result := result ++ body.pop
      result := result.push ({head with column := head.column-removed}.toSite.token "}")
    i := stop
  return result.push tokens.back!

/-- Statement operands can be separated by whitespace when each is a single
    place, literal, or forwarded range. Keep selectors, windows and generic
    arguments attached to their root. The normal call binder owns the modes,
    fresh results and failure continuation in either spelling. -/
def placeCalls (tokens : Array Token) : Array Token := Id.run do
  let mut result := #[]
  let mut copied := 0
  let mut i := 0
  while i+1 < tokens.size do
    let first := tokens[i]!
    -- A static list may span physical lines. Leave every row intact for
    -- familyHeader, even when the first two symbols look like a call.
    if first.text == "static" && tokens[i+1]!.text == "for" &&
        (tokens[i+2]?.any (·.text == "(") || tokens[i+4]?.any (·.text == "[")) then
      while i+1 < tokens.size && tokens[i]!.text != "]" do i := i+1
      i := i+1
      continue
    let start := i
    i := i+1
    while i+1 < tokens.size && tokens[i]!.line == first.line do i := i+1
    let mut head := if ["invoke","isolated"].contains first.text then start+1 else start
    if first.text == "permit" && tokens[start+1]!.text == "[" then
      while head < i && tokens[head]!.text != "]" do head := head+1
      head := head+1
      if head < i && tokens[head]!.text == "invoke" then head := head+1
    if head >= i || !Identifier.valid tokens[head]!.text then continue
    if head == start && ["let","if","else","while","for","with","guard","on","return","fail",
        "goto","static","expand","read","write","drop","clear","match","case","retry","repeat","until",
        "break","continue","yield","unpack!","split","parallel"].contains first.text then continue
    let adjacent := fun (a b : Token) => b.column == a.column + a.text.length
    let mut j := head+1
    while j < i && adjacent tokens[j-1]! tokens[j]! && tokens[j]!.text != "(" do j := j+1
    if j >= i then continue
    let arg := tokens[j]!.text
    if (!Identifier.valid arg && !arg.front.isDigit && arg != ".." && !arg.startsWith "\"") ||
        ["in","then","else","or","either"].contains arg then continue
    -- Mixed expression statements and ordinary type/field declarations have
    -- punctuation between top-level values. Leave those to their own parser.
    let firstArg := j
    let mut out := #[]
    let mut valid := true
    while j < i do
      let t := tokens[j]!
      if ["?","else","->","either","or"].contains t.text then break
      if !Identifier.valid t.text && !t.text.front.isDigit && t.text != ".." &&
          !t.text.startsWith "\"" then valid := false; break
      if !out.isEmpty then out := out.push (t.toSite.token ",")
      out := out.push t
      j := j+1
      while j < i && adjacent tokens[j-1]! tokens[j]! &&
          !["?","->",";","{","}"].contains tokens[j]!.text do
        out := out.push tokens[j]!
        j := j+1
    if !valid || (j < i && !["?","else","->","either","or"].contains tokens[j]!.text) then continue
    result := result ++ tokens.extract copied firstArg
    result := (result.push (tokens[firstArg]!.toSite.token "(")) ++ out
    result := result.push (tokens[j-1]!.toSite.token ")")
    copied := j
  return if copied == 0 then tokens else result ++ tokens.extract copied tokens.size

private def transfers := ["return","fail","goto","break","continue"]

namespace Layout

/-- Close deeper blocks at the first token of the next line. The
    current column and its parents form a nonempty indentation stack. -/
def align (path : String) (first : Token) (level : Nat) (parents : List Nat) (out : Array Token) :
    Except String (Array Token × List Nat) :=
  if level == first.column then .ok (out,parents)
  else match parents with
    | above :: rest =>
      if first.column < level then align path first above rest (out.push (first.toSite.token "}"))
      else mismatch
    | [] => mismatch
where
  mismatch := failAt path first.toSite "S_SYNTAX" s!"inconsistent indentation, align this statement at column {level}"

/-- Find the next physical line, stopping before the final marker.
    The flag records a possible qualified code name in this line. -/
def scan (tokens : Array Token) (row : Nat) (codes : Bool) (pos : Nat) (qualified : Bool) : Nat × Bool :=
  if h : pos+1 < tokens.size then
    let tok := tokens[pos]
    if tok.line == row then
      let found := if codes && !qualified then
        if tok.text == ":" then tokens[pos+1].text == ":" else tok.text.contains ':'
      else qualified
      scan tokens row codes (pos+1) found
    else (pos,qualified)
  else (pos,qualified)
termination_by tokens.size-pos

theorem scan_forward (tokens row codes pos qualified) : pos ≤ (scan tokens row codes pos qualified).1 := by
  rw [scan]
  split
  · dsimp only
    split
    · exact Nat.le_trans (Nat.le_succ _) (scan_forward _ _ _ _ _)
    · exact Nat.le_refl _
  · exact Nat.le_refl _
termination_by tokens.size-pos

theorem scan_progress (active : pos+1 < tokens.size) :
    pos < (scan tokens tokens[pos].line codes pos false).1 := by
  rw [scan,dif_pos active]
  simp only [beq_self_eq_true,↓reduceIte]
  exact scan_forward _ _ _ _ _

inductive Ending where
  | complete
  | semi (site : Site)
  | block (header : Token)

structure Emission where
  tokens : Array Token
  ending : Ending

/-- Expand one logical line. A complete form already carries its own
    terminators. An ordinary statement needs a semicolon, and a block
    header contributes an opening brace at its authored site. -/
def emit (path : String) (line : Array Token) (indented : Bool) : Except String Emission := do
  let mut result := #[]
  let first := line[0]!
  let arm := if line[1]?.any (·.text == "=>") then some 1
    else if line[1]?.any (fun t => t.text == "|" || t.text == "(") then line.findIdx? (·.text == "=>") else none
  let assigned := line[1]?.any (fun t => ["=",":="].contains t.text) || line[2]?.any (·.text == "=")
  let pending := (!assigned && ["if","else","while","for","with","match","retry","repeat"].contains first.text && !(first.text == "match" && line[1]?.any (·.text == "(")) && line.back!.text != ":") || arm == some (line.size-1) ||
    (indented && first.text == "let" && line.any (·.text == "fn")) ||
    (first.text == "on" && line.size == 2 && line.back!.text == "fail")
  if let some recovery := line.findIdx? (·.text == "or") then
    if line[recovery+1]?.any (·.text == "return") && !pending then
      let site := line[recovery]!.toSite
      result := #[site.token "{",site.token "on",site.token "fail"] ++ line.extract (recovery+1) line.size ++
        #[site.token ";"] ++ line.extract 0 recovery ++ #[site.token ";",site.token "}"]
      return ⟨result,.complete⟩
  if let some eq := line.findIdx? (·.text == "=") then
    if line[eq+1]?.any (·.text == "if") &&
        (eq == 1 || line[1]?.any (·.text == ",") || line[1]?.any (·.text == ".")) then
      result ← conditionalArms path (line.extract (eq+1) line.size) (line.extract 0 (eq+1))
      return ⟨result,.complete⟩
  if pending && first.text == "if" then
    -- With an indented body a transfer name may occur as a place in the condition.
    let exits := if indented then ["return","fail"] else transfers
    if let some at_ := statementBoundary line ("then" :: exits) then
      if line[at_]!.text == "then" then result ← conditionalArms path line #[first.toSite.token "return"]
      else
        result := line.extract 0 at_ ++ #[first.toSite.token "{"] ++ line.extract at_ line.size ++
          #[first.toSite.token ";",first.toSite.token "}"]
      return ⟨result,.complete⟩
  if let some arrow := arm then
    -- A constant return needs no shared computation. Keeping that exit at
    -- each byte match lets the extent dispatch specialize its own bucket.
    if first.text.startsWith "\"" && arrow > 1 && line.size == arrow+2 && line.back!.text.front.isDigit then
      let alternatives := line.extract 0 arrow
      if alternatives.size % 2 == 1 && alternatives.toList.zipIdx.all (fun (key,i) =>
          if i % 2 == 0 then key.text.startsWith "\"" else key.text == "|") then
        for key in alternatives do
          if key.text == "|" then continue
          result := result ++ #[key.toSite.token "case",key,line[arrow]!,key.toSite.token "{",
            key.toSite.token "return",line.back!,key.toSite.token ";",key.toSite.token "}"]
        return ⟨result,.complete⟩
    result := result.push (first.toSite.token "case") ++ line.extract 0 (arrow+1)
    if !pending then
      let body := line.extract (arrow+1) line.size
      let value := !transfers.contains body[0]!.text && !body[1]?.any (·.text == "=")
      result := result.push (first.toSite.token "{")
      if body[0]!.text == "if" then
        result := result ++ (← conditionalArms path body #[first.toSite.token "return"])
      else
        if value then result := result.push (body[0]!.toSite.token "return")
        result := result ++ body
        result := result.push (line.back!.toSite.token ";")
      result := result.push (line.back!.toSite.token "}")
      return ⟨result,.complete⟩
  else if line.size ≥ 3 && line[2]!.text == "=" &&
      ["+","-","*","/","%","+%","-%","*%","&","|","^","<<",">>","<<%",">>%"].contains line[1]!.text then
    result := #[first,line[2]!,first,line[1]!,first.toSite.token "("] ++ line.extract 3 line.size
    result := result.push (line.back!.toSite.token ")")
  else result := line
  if pending then return ⟨result,.block first⟩
  if line.back!.text != ":" then return ⟨result,.semi first.toSite⟩
  return ⟨result,.complete⟩

def finish (eof : Token) (parents : List Nat) (out : Array Token) :=
  let close := eof.toSite.token "}"
  let out := parents.foldl (fun xs _ => xs.push close) out
  (out.push close).push eof

/-- Resolve any family labels, and require a deeper child for a block
    header. The pending delimiter still carries the header's location. -/
def render (path : String) (tokens : Array Token) (codes : Codes) (start stop : Nat)
    (qualified : Bool) : Except String Emission := do
  let line := tokens.extract start stop
  let input := if qualified then codes.resolve path line else .ok line
  let line ← input
  let indented := stop+1 < tokens.size && tokens[stop]!.column > line[0]!.column
  let emission ← emit path line indented
  if let .block first := emission.ending then
    unless indented do
      return ← failAt path first.toSite "S_SYNTAX"
        s!"expected an indented block after '{first.text}', start its body beyond column {first.column}"
  return emission

def Emission.write (e : Emission) (out : Array Token) :=
  let out := out ++ e.tokens
  match e.ending with
  | .complete => out
  | .semi site => out.push (site.token ";")
  | .block first => out.push (first.toSite.token "{")

def Ending.opens : Ending → Bool
  | .block _ => true
  | _ => false

/-- Assemble braced syntax from consecutive input lines. An explicit
    brace at a line head passes through at its original location. -/
def walk (path : String) (tokens : Array Token) (codes : Codes) (hasCodes : Bool)
    (pos level : Nat) (parents : List Nat) (out : Array Token) : Except String (Array Token) := do
  if active : pos+1 < tokens.size then
    let head := tokens[pos]
    let (out,parents) ← align path head level parents out
    if head.text == "{" || head.text == "}" then
      walk path tokens codes hasCodes (pos+1) head.column parents (out.push head)
    else
      have progress : pos < (scan tokens tokens[pos].line hasCodes pos false).1 := scan_progress active
      let row := scan tokens head.line hasCodes pos false
      let stop := row.1
      let emission ← render path tokens codes pos stop row.2
      let level := if emission.ending.opens then tokens[stop]!.column else head.column
      let parents := if emission.ending.opens then head.column :: parents else parents
      walk path tokens codes hasCodes stop level parents (emission.write out)
  else return finish tokens.back! parents out
termination_by tokens.size-pos
decreasing_by all_goals omega

def read (path : String) (tokens : Array Token) (codes : Codes) : Except String (Array Token) :=
  let first := tokens[0]!
  walk path tokens codes (!codes.direct.isEmpty || codes.indirect.isSome) 0 first.column [] #[first.toSite.token "{"]

end Layout

def Header.exits (h : Header) (arithmetic : WordArithmetic := .checked)
    (qualifier := "") : Except String LogicalExits := do
  let procedure := h.declaration.procedure.get!
  let claimed := h.inputs.filter (·.mode == "take")
  let cleanup := fun (fields : List String) =>
    claimed.filter (fun p => !fields.contains p.name) |>.map (·.name)
  let floatParam ← if procedure.name.contains ':' then do
    let d ← Core.declaredProc procedure.name
    pure (if d.floatFamily then d.params.head? else none)
    else pure none
  return {
    floatParam, qualifier
    arithmetic := h.declaration.wordArithmetic.getD arithmetic
    success := h.outputs.map (·.name), failure := h.failure
    clearSuccess := cleanup (h.outputs.map (·.name)), clearFailure := cleanup h.failure
    declaration := h.declaration.header
    readOnly := (h.inputs.filter fun p => p.mode.isEmpty).map (·.name)
  }

def prepareBody (path : String) (tokens : Array Token) (codes : Codes) := do
  let expanded ← expandStatic codes path (placeCalls tokens)
  Layout.read path expanded codes

def Header.expressionBody (h : Header) (path : String) (codes : Codes := {}) : Except String (Array Token) := do
  let s := h.expression[0]!.toSite
  let body := if h.expression[0]!.text == "if" || h.outputs.isEmpty then h.expression
    else #[s.token "return"] ++ h.expression
  prepareBody path (body.push (s.token "<eof>")) codes

def Header.body (h : Header) (path source : String) (firstLine : Nat) (codes : Codes := {}) : Except String (Array Token) := do
  if h.expression.isEmpty then prepareBody path (← lexFrame path source firstLine) codes
  else h.expressionBody path codes

end Vive.Surface.Frame.Logical
