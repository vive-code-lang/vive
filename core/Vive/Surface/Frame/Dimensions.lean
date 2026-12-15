-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax
import Vive.Surface.Frame.CodeColumns.Cells
import Vive.Surface.Frame.Logical.Rows
import Vive.Surface.Frame.Operands.Paths
import Vive.Surface.Frame.TypeNames
import Vive.Surface.IntegerConstant

/-! Array dimensions use the ordinary expression parser and exact integer
    arithmetic. Resolve only the families an array expression mentions. -/
namespace Vive.Surface.Frame.Dimension

private def countText (ts : Array Token) := String.join (ts.toList.map (·.text))

def key (ts : Array Token) := TypeNames.dimensionKey (countText ts)

/-- A count follows a comma in an explicit array or opens a trailing
    dimension. Counts contain no nested type arguments or indexes. -/
def stop? (ts : Array Token) (start : Nat) (suffix := false) : Option Nat := Id.run do
  for i in [start:ts.size] do
    let token := ts[i]!.text
    if (if suffix then token == "]" else token == ">" || token == ">>") then
      if i == start || (i == start+1 && ts[start]!.text.front.isDigit) then return none
      -- A malformed spelling like `1 2+3` must not reuse the binding for `12+3`.
      return if (Parser.splitWord? ts start i).isNone then some i else none
    if [",", "<", "[", "]", ">", ">>"].contains token then return none
  return none

/-- A count belongs to its explicit array head or its bracket suffix. -/
structure Count where
  first : Nat
  stop : Nat
  owner : Nat

/-- Find explicit counts and possible bracket dimensions. The
    enclosing row determines which bracket suffixes index values. -/
def uses (ts : Array Token) (suffixes := true) : Array Count := Id.run do
  let mut arrays : List (Option Nat) := []
  let mut uses := #[]
  for i in [:ts.size] do
    match ts[i]!.text with
    | "<" => arrays := (if Logical.Rows.arrayHead ts[i-1]!.text then some (i-1) else none) :: arrays
    | ">" => arrays := arrays.drop 1
    | ">>" => arrays := arrays.drop 2
    | "," | "[" =>
      let suffix := ts[i]!.text == "["
      if suffix && !suffixes then continue
      let some owner := if suffix then some (i+1) else arrays.headD none | continue
      if let some stop := stop? ts (i+1) suffix then
        uses := uses.push ⟨i+1,stop,owner⟩
    | _ => pure ()
  return uses

/-- Preserve the first missing catalog even if another subexpression
    cannot produce a fixed integer. -/
abbrev Amount := Except (Option Token) Int

def compute (length? : Token → Option Nat) : Expr → Amount
  | .literal _ n => .ok n
  | .field base f => do
    unless f.text == "len" do throw none
    let some t := catalogName? base | throw none
    let some n := length? t | throw (some t)
    return n
  | .binary op x y =>
    Expr.foldInfix (m := Id) (fun _ => true) op x y (fun arg _ => compute length? arg)
      (fun t _ _ => applyOp t)
  | _ => .error none
where
  @[inline] applyOp (op : Token) (left right : Amount) : Amount :=
    match left,right with
    | .error (some t),_ | _,.error (some t) => .error (some t)
    | .ok x,.ok y =>
      let kind := IntegerOp.parse? op.text
      if kind.any (fun f => f matches .add | .sub | .mul | .div | .rem) then
        (IntegerConstant.operation kind "" op x y false .u64).mapError (fun _ => none)
      else .error none
    | _,_ => .error none

def fold (length? : Token → Option Nat) (e : Expr) := (compute length? e).toOption

def length? (codes : Codes) (t : Token) :=
  (codes.groupAt? t).map (·.members.size)

abbrev phrase (ts expanded : Array Token) :=
  let run : Parse Expr := do let e ← expression; expect "<eof>"; return e
  (Pass.finish run {path := "",tokens := expanded.push {ts.back! with text := "<eof>"}}).toOption

/-- Report a failed count from the same tokens and expression that
    supplied the code references, catalog lengths and arithmetic. -/
def evaluate (codes : Codes) (ts : Array Token) : Except (Option SyntaxIssue) (Array Token × String) := do
  let out ← (codes.bindReferences ts (some (CodeColumns.unsignedCell codes))).mapError some
  let some (e,_) := phrase ts out | throw none
  match compute (length? codes) e with
  | .ok n => return (out,toString n)
  | .error missing => throw <| missing.map fun t =>
    if (codes.definition? t.toSite).isSome then SyntaxIssue.missing t
    else ⟨t,s!"unknown catalog '{t.text}' in array count"⟩

def readCount (codes : Codes) (ts : Array Token) : SyntaxResult (Array Token × String) :=
  match evaluate codes ts with
  | .ok result => .ok result
  | .error issue =>
    let text := countText ts
    match primitiveCell? text with
    | some n => .ok (ts,toString n)
    | none => .error (issue.getD ⟨ts[0]!,s!"cannot evaluate array count '{text}' as a fixed integer"⟩)

def required (codes : Codes) (ts : Array Token) := (readCount codes ts).map Prod.snd

def readAt (path : String) (codes : Codes) (ts : Array Token) :=
  (SyntaxResult.inFile path (required codes ts)).map some

private def location (ts : Array Token) := (ts[0]!.sourceLine,ts[0]!.sourceColumn)

/-- A generated count can mix names from the caller and the template.
    Bind it at its own site. Only the file's other counts share a spelling. -/
def bind (codes : Codes) (known : String → Bool) (types : TypeNames) (ts : Array Token) : TypeNames :=
  let here := fun value => {types with counts := types.counts.insert (location ts) value}
  if ts.any (fun t => (codes.definition? t.toSite).isSome) then
    here (Thunk.mk fun _ => required codes ts)
  else
    let name := key ts
    if types.bindings.contains name then types else
    match readCount codes ts with
    | .ok (expanded,literal) => (types.insert name literal).insert (key expanded) literal
    | .error issue =>
      -- A catalog that failed to expand still owns its name. Let its
      -- declaration report the cause before any use of its length.
      if known issue.token.text && (codes.groupAt? issue.token).isNone then types
      else here (Thunk.pure (.error issue))

def bound? (env : TypeNames) (ts : Array Token) :=
  match env.counts[location ts]? with
  | some value => value.get.toOption
  | none => env.bindings[key ts]?

/-- The initialized prefix is a role in the last argument of an explicit
    array, even when a type has the same name. -/
@[inline] def Count.isPrefix (c : Count) (t : Token) :=
  c.first != c.owner && c.stop == c.first+1 && (t.text == "prefix" || t.text == "`prefix`")

/-- Keep the first token's site and span the whole count so the next
    delimiter still adjoins its operand in a spaced instruction. -/
@[specialize] def substitute [Monad m] (ts : Array Token) (counts : Array Count)
    (read : Array Token → m (Option String)) : m (Array Token) := do
  let mut out := #[]
  let mut start := 0
  for c in counts do
    let t := ts[c.first]!
    let marker := c.isPrefix t
    let some value ← if marker then pure (some "prefix") else read (ts.extract c.first c.stop) | continue
    let role := if marker then .signatureType value else t.role
    out := (out ++ ts.extract start c.first).push {t.through ts[c.stop-1]! with text := value, role}
    start := c.stop
  return if start == 0 then ts else out ++ ts.extract start ts.size

private def withCounts (name? : Site → String → Option String) (read : Array Token → SyntaxResult (Option String)) : TypeLookup :=
  {name?, counts := fun ts => do
    unless ts.any (fun t => t.text == "[" || Logical.Rows.arrayHead t.text) do return ts
    let ts := ts.toArray
    return (← substitute ts (uses ts) fun count => read (count.map Token.operandName)).toList}

def lookup (env : TypeNames) (name? : Site → String → Option String) : TypeLookup :=
  withCounts name? fun count =>
    match env.counts[location count]? with
    | some value => value.get.map some
    | none => pure env.bindings[key count]?

/-- A file without a template needs only the count reader. -/
@[inline] def pending? (env : TypeNames) (bindCounts := lookup env) : Option TypeLookup :=
  if env.counts.isEmpty then none else some (bindCounts fun _ name => some name)

/-- Resolve before a stored role loses its token sites. A missing catalog
    cannot then acquire a count from the importing file. -/
def declared (codes : Codes) (name? : Site → String → Option String) : TypeLookup :=
  withCounts name? fun count => (required codes count).map some

end Vive.Surface.Frame.Dimension
