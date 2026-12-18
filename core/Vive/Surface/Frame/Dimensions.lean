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

def fold : Expr → Option Int
  | .call ty ⟨[.literal _ n]⟩ => do
    let rep ← StaticWord.integer? ty.text
    guard ((Core.IntDomain.full rep).contains n)
    return n
  | .literal _ n => some n
  | .binary op x y =>
    Expr.foldInfix (m := Id) (fun _ => true) op x y (fun arg _ => fold arg) (fun t _ _ => applyOp t)
  | _ => none
where
  @[inline] applyOp (op : Token) (left right : Option Int) : Option Int := do
    let kind := IntegerOp.parse? op.text
    guard (kind.any (fun f => f matches .add | .sub | .mul | .div | .rem))
    (IntegerConstant.operation kind "" op (← left) (← right) false .u64).toOption

abbrev phrase (ts expanded : Array Token) :=
  let run : Parse Expr := do let e ← expression; expect "<eof>"; return e
  (Pass.finish run {path := "",tokens := expanded.push {ts.back! with text := "<eof>"}}).toOption

/-- Report a failed count from the same tokens and expression that
    supplied the code references, catalog lengths and arithmetic. -/
def integer (codes : Codes) (ts : Array Token) : Except (Option SyntaxIssue) Int := do
  let out ← (codes.bindReferences ts (some (CodeColumns.readCell .count codes))).mapError some
  let some (e,_) := phrase ts out | throw none
  let some n := fold e | throw none
  return n

def readCount (codes : Codes) (ts : Array Token) : SyntaxResult String :=
  match integer codes ts with
  | .ok n => .ok (toString n)
  | .error issue =>
    let text := countText ts
    match primitiveCell? text with
    | some n => .ok (toString n)
    | none =>
      let expected : SyntaxIssue := match ts.find? (·.text == ":") with
        | some t => ⟨t,"use '::' to select a catalog member in an array count"⟩
        | none => ⟨ts[0]!,s!"cannot evaluate array count '{text}' as a fixed integer"⟩
      .error (issue.getD expected)

def readAt (path : String) (codes : Codes) (ts : Array Token) :=
  (SyntaxResult.inFile path (readCount codes ts)).map some

/-- A generated row can get every operand from the caller. -/
def siteBound (codes : Codes) (ts : Array Token) :=
  codes.fragmentSites[ts[0]!.line-1]?.any (fun r => r.instance?.isSome || r.fragment.isSome || !r.changes.isEmpty) ||
    ts.any (fun t => (codes.definition? t.toSite).isSome)

/-- A physical count has a file spelling. Generated types resolve their
    operands before storage, while the individual sites are available. -/
def spelling? (file : Thunk Codes) (text : String) : Option String := do
  guard (text.any fun c => c matches ':' | '.' | '(' | '+' | '-' | '*' | '/' | '%')
  let ts ← (lex "" text 1).toOption
  guard (ts.size > 1)
  (readCount file.get ts.pop).toOption

/-- A memoized physical spelling computes exactly the file reader's result. -/
abbrev SpellingIndex (file : Thunk Codes) := Std.DHashMap String fun text =>
  {size : Thunk (Option String) // size = Thunk.mk fun _ => spelling? file text}

def scope (catalog : Thunk Codes) (known : String → Bool)
    (spellings : Option (SpellingIndex catalog) := none) : TypeNames :=
  let read : Array Token → SyntaxResult (Option String) := fun ts =>
    let codes := catalog.get
    match readCount codes ts with
    | .ok literal => .ok (some literal)
    | .error issue =>
      -- An invalid catalog reports its cause before any use of its length.
      if known issue.token.text && (codes.groupAt? issue.token).isNone && !siteBound codes ts then .ok none
      else .error issue
  let find := fun name => spellings.bind fun index =>
    match index.get? name with
    | some result => result.val.get
    | none => spelling? catalog name
  let pending := spellings.all fun index =>
    index.fold (fun need text size => need || text.contains '`' || size.val.get.isNone) false
  {counts := some ⟨read,find,pending⟩}

def resolve (env : TypeNames) (ts : Array Token) : SyntaxResult (Option String) :=
  match env.counts with
  | some counts => counts.read ts
  | none => .ok none

def bound? (env : TypeNames) (ts : Array Token) : Option String := (resolve env ts).toOption.bind id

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
    let role := if marker then .signatureType value else .ordinary
    let word := t.through ts[c.stop-1]!
    out := (out ++ ts.extract start c.first).push {word with text := value,role}
    start := c.stop
  return if start == 0 then ts else out ++ ts.extract start ts.size

private def withCounts (name? : Site → String → Option String) (read : Array Token → SyntaxResult (Option String)) : TypeLookup :=
  {name?, counts := fun ts => do
    unless ts.any (fun t => t.text == "[" || Logical.Rows.arrayHead t.text) do return ts
    let ts := ts.toArray
    return (← substitute ts (uses ts) fun count => read (count.map Token.operandName)).toList}

def lookup (env : TypeNames) (name? : Site → String → Option String) : TypeLookup :=
  withCounts name? (resolve env)

/-- A file without a template needs only the count reader. -/
@[inline] def pending? (env : TypeNames) (bindCounts := lookup env) : Option TypeLookup :=
  if env.counts.any (·.pending) then some (bindCounts fun _ name => some name) else none

/-- Resolve before a stored role loses its token sites. A missing catalog
    cannot then acquire a count from the importing file. -/
def declared (codes : Codes) (name? : Site → String → Option String) : TypeLookup :=
  withCounts name? fun count => (readCount codes count).map some

end Vive.Surface.Frame.Dimension
