-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Static.Elements
import Vive.Analysis.ResultOrder
import Vive.Surface.Syntax.Equality

/-! Static directives select a contiguous indented body before
    ordinary layout. An enabled condition translates its children's
    columns into the containing scope. A family substitutes each
    row and reads each nested selector in the enclosing scope. -/
namespace Vive.Surface.Frame.Logical
namespace Static

inductive Directive
  | condition (test : Option Bool)
  | family (selection : Family)

/-- A value named `static` may precede the `else` of an expression. -/
def alternative (tokens : Array Token) (i : Nat) :=
  tokens[i+1]!.text == "else" && tokens[i+1]!.line == tokens[i]!.line &&
    (i == 0 || tokens[i-1]!.line != tokens[i]!.line)

def read (tables : Family.Scope) (path : String) (tokens : Array Token) (i : Nat) (supplied? : Option (Token → Bool) := none) : Except String (Directive × Nat) := do
  let view := selectorView tokens i supplied?
  if FamilyDirective.operation tokens i == "let" then
    let (key,v,next) ← StaticWord.read tables.constants path view.tokens view.start
    return (.family {names := #[key],rows := #[#[v]]},next+view.offset)
  if tokens[i+1]!.text == "if" then
    let (n,first) ← StaticWord.atLine tables.constants path view.tokens tokens[i]!.toSite (view.start+2)
    return (.condition (some (← n.condition path tokens[i+2]!.toSite)),first+view.offset)
  else if tokens[i+1]!.text == "else" then
    return (.condition none,i+2)
  else
    let (f,c) ← Pass.finish (familyHeader (some tables) (tokens[i+1]!.text == "expand")) {path,tokens := view.tokens,pos := view.start}
    let finish := c.pos+view.offset
    if tokens[finish-1]!.text == "]" || Rows.reaches tokens i (finish-1) 0 then return (.family f,finish)
    else failAt path tokens[i]!.toSite "S_SYNTAX" "keep a static selection on one logical line"

abbrev limit := Rows.indented

structure Region where
  stop : Nat
  shift : Nat

def region (path : String) (tokens : Array Token) (anchor : Token) (first : Nat) : Except String Region := do
  if first+1 ≥ tokens.size || tokens[first]!.column <= anchor.column || tokens[first]!.line == tokens[first-1]!.line then
    failAt path anchor.toSite "S_SYNTAX" "expected an indented static body"
  return ⟨limit tokens anchor.column first,tokens[first]!.column-anchor.column⟩

/-- A public binding includes every sibling. A private binding ends
    when a sibling leaves the issuing invocation. Keep a following
    static else with its condition, even across two invocations. -/
@[inline] def privateColumn? (tables : Family.Scope) (tokens : Array Token) (i : Nat) : Option (Nat → Nat) :=
  let head := tokens[i]!
  let key := tokens[i+1]!.text
  let plain := head.column-1
  let origin := tables.privateRoots head.line
  if !privateName key then none
  else if h : origin.owns key then some fun j =>
    let t := tokens[j]!
    if t.column != head.column then plain else
      let next := tables.privateRoots t.line
      let same := withPtrEq origin next (fun _ => next.owns key) (fun eq => eq ▸ h)
      if same || (t.text == "static" && alternative tokens j) then plain else head.column
  else none

/-- The nested slice also contains later sibling constants. Keep the
    caller's suffix if one of those bindings crosses the return. -/
def sharedSuffix (tables : Family.Scope) (ts : Array Token) (i first stop : Nat) : Bool := Id.run do
  if stop+1 ≥ ts.size || ts[stop]!.column != ts[i]!.column then return false
  for j in [first:stop] do
    let t := ts[j]!
    if t.column == ts[i]!.column && t.text == "static" && FamilyDirective.operation ts j == "let" then
      let name := ts[j+1]!.text
      if !privateName name || (tables.privateRoots ts[stop]!.line).owns name then return true
  return false

def area (tables : Family.Scope) (path : String) (tokens : Array Token) (i first : Nat) : Except String Region :=
  if FamilyDirective.operation tokens i == "let" then
    let stop := match privateColumn? tables tokens i with
      | some col =>
        let cut := Rows.untilColumn tokens col first
        if sharedSuffix tables tokens i first cut then limit tokens (tokens[i]!.column-1) first else cut
      | none => limit tokens (tokens[i]!.column-1) first
    .ok ⟨stop,0⟩
  else region path tokens tokens[i]! first

structure Level where
  column : Nat
  removed : Nat
  stop : Nat
  test : Option Bool
  value? : Option (String × Expr × Array Token)

/-- An else can follow several closing levels. Only the if ending here
    at its own column supplies a test. An else itself supplies none. -/
def choose (path : String) (head : Token) (i : Nat) (levels : List Level) : Option Bool → Except String Bool
  | some b => .ok b
  | none =>
    let level := levels.find? fun l => l.column == head.column && l.stop == i
    StaticWord.otherwise path head.toSite (level.bind (·.test))

def scope (i : Nat) (active : List Level) := active.dropWhile (·.stop <= i)

/-- A copy needs new identities only if it contains private bindings.
    Names in scope at the selector still belong to their enclosing invocation. -/
def copyScope (tables : Family.Scope) (line : Nat) (ts : Array Token) : Option PrivateRoots :=
  -- A range or field projection can select a private name absent from the tokens.
  let indirect := fun (t : Token) =>
    let roots := tables.privateRoots t.sourceLine
    roots.selected?.isSome || roleMarker t.text && !roots.get.isEmpty
  if ts.any (fun t => privateName t.text || indirect t) then some (tables.privateRoots line)
  else none

def copyName (outer : PrivateRoots) (stamp key : String) : String :=
  if !privateName key || outer.owns key then key
  else Identifier.privatePrefix ++ stamp ++ key.drop Identifier.privatePrefix.length

def copyToken (outer : PrivateRoots) (line : Nat) (stamp : String) (t : Token) : Token :=
  if roleMarker t.text then
    {t with role := t.role.recordRange (.copy line stamp)}
  else
    let text := copyName outer stamp t.text
    let role := match t.role with
      | .privateWord key formal => .privateWord (if formal.isSome then key else copyName outer stamp key) formal
      | .composed marks =>
        -- The stamp lengthens the first private root and moves its suffix.
        let shifted := if text == t.text then marks else marks.map fun (off,m) =>
          if off == 0 then (0,{m with width := m.width + stamp.length}) else (off+stamp.length,m)
        TokenRole.composed shifted
      | role => role
    {t with text,role}

def copiedBody (outer : Option PrivateRoots) (line n : Nat) (body : Array Token) :=
  if n == 0 || outer.isNone then body
  else body.map (copyToken (outer.getD (.pure {})) line s!"s{line}_{n}_")

/-- A repeated invocation loses access to its new places before
    the next copy. A splice within one invocation keeps its places. -/
def repeatsCalls (tables : Family.Scope) (line : Nat) (body : Array Token) (repeated : Bool) :=
  let issuer := fun n => tables.sites[n-1]?.bind (·.statement?)
  repeated && !tables.sites.isEmpty &&
    body.any (fun t => (issuer t.line).any (fun id => issuer line != some id))

/-- A splice ends a logical line, even when the next copy of a single
    statement has the same source line number. Only `for` opens a scope. -/
def enclose (out : Array Token) (anchor : Token) (splice : Bool) (body : Array Token)
    (outer : Option PrivateRoots) (n : Nat) (repeated : Bool) :=
  let body := copiedBody outer anchor.line n body
  if splice then (out ++ body.pop).push (anchor.toSite.token (if repeated then "<splice>" else "\n"))
  else ((out.push (anchor.toSite.token "<indent>")) ++ body.pop).push (anchor.toSite.token "<dedent>")

/-- Parentheses can place an ordinary value named `static` on a fresh
    physical line. Directive recognition resumes at the next logical row. -/
def written (ts : Array Token) (first last removed : Nat) :=
  let row := ts.extract first last
  RowBinding.dedent row removed

private def issue? (tables : Family.Scope) (t : Token) : Option (String × Nat × Nat) := do
  let row ← tables.sites[t.sourceLine-1]?
  guard row.fragment.isSome
  let issued := (row.token t.sourceColumn).uses row
  issued.findSome? fun (site,use) => match use with
    | .malformed col => some (site.1,site.2,col)
    | _ => none

def joinedHyphen (tables : Family.Scope) (t : Token) : Token :=
  if t.text != "-" then t else
  match issue? tables t with
  | none => t
  | some (file,line,_) => {t with part := .assembled file line t.ordinal}

def boundInputs (pending : Option RowBinding.Context) (tables : Family.Scope) (tokens : Array Token) :=
  let (pending,ts) := RowBinding.rebind pending tables tokens
  let marked := !tables.sites.isEmpty && ts.any (·.text == "-")
  (pending,if marked then (ts.pop.map (joinedHyphen tables)).push ts.back! else ts)

private def joins (src : Token) : Bool := Id.run do
  let input := src.text
  if input.contains Identifier.privatePrefix.front && Substitution.nameSpelling input then
    return match src.role with
      | .composed [(0,m)] => m.width < input.length
      | .composed _ => true
      | _ => !input.startsWith Identifier.privatePrefix
  if !input.contains '{' || Family.bracedName input then return false
  let .ok raw := lex "" input 1 | return false
  if !Substitution.joinedStart raw 0 then return false
  let (stop,_) := Template.gather raw 0 ""
  return stop+1 == raw.size && stop != (Template.piece raw 0 "" id).1

private def markedRow (row : RowOrigin) : Bool :=
  row.joins?.isSome || !row.changes.isEmpty && row.fragment.any fun source =>
    source.keys.fold (init := false) fun marked _ key =>
      marked || key.parameters.any (fun (_,uses) => uses.any (·.2 matches .malformed _))

def invalidName? (pending : Option RowBinding.Context) (tables : Family.Scope) (path : String)
    (tokens : Array Token) (first last : Nat) : Option Site := Id.run do
  if tables.sites.isEmpty && pending.isNone then return none
  let mut seen := 0
  let mut marked := false
  for j in [first:last] do
    let t := tokens[j]!
    if t.text == "-" then continue
    if t.sourceLine != seen then
      seen := t.sourceLine
      marked := tables.sites[seen-1]?.any markedRow
    if marked then if let some (file,line,col) := issue? tables t then
      return some (if file == path then Site.atPosition line col else t.toSite)
    let some p := pending | continue
    let some src := p.template[j]? | continue
    if t.text != src.text && joins src && !Substitution.nameSpelling t.operandName.text then
      let ctx := p.inside j
      -- The row can bind an already constructed name to an arbitrary value.
      if (ctx.lexical.binding? ctx.env src 0 src.text src.text).isSome then continue
      return some t.toSite
  return none

def issuedNames (pending : Option RowBinding.Context) (tables : Family.Scope) (path : String)
    (tokens : Array Token) (first last : Nat) : Except String Unit :=
  match invalidName? pending tables path tokens first last with
  | some site => failAt path site "S_SYNTAX" "joined inputs must form one name"
  | none => .ok ()

open scoped Vive.Analysis.ResultOrder Lean.Order

/-- An issued initializer can have an open test inside a list whose
    shape was supplied already. Only an open list admits unknown rows. -/
structure Offer where
  supplied : Token → Bool
  cells : Token → Bool
  splice : Token → Bool := fun _ => false
  openRows : Bool
  /-- Retain the instantiated tests for consumers of the selected operand. -/
  predicates : Bool := false
  copy? : Option (String → String) := none

/-- A label with an open ordinal still binds a name. Use an inaccessible
    identity, distinct from the local that can be shadowed in the next row. -/
def labelSlot (line : Nat) := privateStem ++ "label" ++ toString line

private def Offer.label? (o : Offer) (path : String)
    (tokens : Array Token) (i : Nat) : Option Directive := do
  guard (o.predicates && FamilyDirective.operation tokens i == "let")
  let (key,c) ← (StaticWord.binder path tokens i).toOption
  guard (tokens[c.pos]?.any (·.operandName.text == "nameof"))
  -- A caller's catalog hole has no book yet. Keep its label distinct
  -- from the literal spelling of a later column.
  let terms := rowTemplate (tokens.extract c.pos (Rows.stop tokens i))
  let terms := terms.map fun t =>
    if Family.bracedName t.text then t.toSite.token (Family.unbraced t.text) else t
  let _ ← StaticWord.nameOf? terms
  return .family {names := #[key],rows := #[#[privateSymbol (labelSlot tokens[i]!.line)]]}

/-- In a review, a skipped initializer leaves an input unbound.
    A new column copying that input still selects the old slot. -/
private def retainCopies (selection : Family) (offer : Option Offer) :=
  (offer.bind (·.copy?)).elim selection fun copied =>
    if !selection.names.any privateName then selection else
    let rows := selection.rows.map fun row => row.mapIdx fun i value =>
      if value == selection.names[i]! && privateName value then copied value else value
    {selection with rows}

/-- An open operand has no authored spelling. Give the expression reader
    a name while retaining its site for repeated tests. -/
private def openOperand (t : Token) : Token :=
  {t.toSite.token "operand" with role := .spelling ""}

private def isOpen (t : Token) := t.role matches .spelling ""

/-- A repeated slot in a row denotes one input. Equal current spellings
    from independent arguments cannot establish this identity. -/
private def sameInput (tables : Family.Scope) (a b : Token) : Bool := Id.run do
  if a.text != b.text || isOpen a != isOpen b then return false
  if a.sourceLine == b.sourceLine && a.sourceColumn == b.sourceColumn && a.part == b.part then return true
  let some u := tables.sites[a.sourceLine-1]? | return false
  let some v := tables.sites[b.sourceLine-1]? | return false
  let left := u.token a.sourceColumn
  let right := v.token b.sourceColumn
  match left,right with
  | .bound k _ i, .bound l _ j =>
    if k != l || i != j then return false
    if a.sourceLine == b.sourceLine then return true
    let uses := left.operandUses u a.sourceColumn
    let actual := fun (row : RowOrigin) => row.caller[k]? <|> Family.explicit? row.caller (Family.unbraced k)
    let uarg := actual u
    -- A quoted static input can carry its identity in a resolved local mark.
    return !uses.isEmpty && uses == right.operandUses v b.sourceColumn &&
      u.statement?.isSome && u.statement? == v.statement? && uarg == actual v &&
      (uarg.isSome || (left.mark? u).any fun mark => mark.pending?.isNone && right.mark? v == some mark)
  | .literal, .literal =>
    return !isOpen a &&
      (a.sourceLine == b.sourceLine || u.statement?.isSome && u.statement? == v.statement?)
  | _, _ => return false

private def sameTest (same : Token → Token → Bool) : Expr → Expr → Bool
  | .name a, .name b => same a b
  | .literal _ x, .literal _ y => x == y
  | .boolean _ x, .boolean _ y => x == y
  | .unary op x, .unary other y => op.text == other.text && sameTest same x y
  | left@(.binary op x y), right@(.binary other a b) =>
    -- Assignments share their located expressions. If both tests
    -- repeat an operand, one comparison accounts for both copies.
    left == right || op.text == other.text && sameTest same x a &&
      (x == y && a == b || sameTest same y b)
  | _, _ => false

/-- Keep the unresolved part of a Boolean while a sibling or a
    repeated test can still decide the arm. -/
def reduceTest (tables : Family.Scope) (path : String) (lookup : Token → Option Expr)
    (same : Token → Token → Bool) (term : Expr) : Expr :=
  match term with
  | .name t => (lookup t).getD term
  | .unary op@{text := "!",..} x => flip op (reduceTest tables path lookup same x)
  | .binary op x y =>
    if op.text == "&&" || op.text == "||" then
      let short := op.text == "||"
      let left := reduceTest tables path lookup same x
      if let .boolean _ b := left then
        if b == short then left else reduceTest tables path lookup same y
      else
        let right := reduceTest tables path lookup same y
        if let .boolean _ b := right then
          if b == short then right else left
        else if opposite left right || opposite right left then .boolean op.toSite short
        else if !short && disjoint left right then .boolean op.toSite false
        else .binary op left right
    else if op.text == "==" || op.text == "!=" then
      let equal := op.text == "=="
      let a := reduceTest tables path lookup same x
      let b := reduceTest tables path lookup same y
      if sameTest same a b then .boolean op.toSite equal
      else if opposite a b || opposite b a then .boolean op.toSite (!equal)
      else if let .boolean _ v := a then if v == equal then b else flip op b
      else if let .boolean _ v := b then if v == equal then a else flip op a
      else closed (.binary op a b)
    else closed (.binary op (reduceTest tables path lookup same x) (reduceTest tables path lookup same y))
  | .unary op x => closed (.unary op (reduceTest tables path lookup same x))
  | _ => closed term
where
  flip (op : Token) : Expr → Expr
    | .boolean _ b => .boolean op.toSite (!b)
    | .unary {text := "!",..} value => value
    | e => .unary (op.toSite.token "!") e
  opposite : Expr → Expr → Bool
    | .unary {text := "!", ..} x, y => sameTest same x y
    | _, _ => false
  disjoint : Expr → Expr → Bool
    | .binary {text := "==", ..} x (.literal _ a), .binary {text := "==", ..} y (.literal _ b) =>
      a != b && sameTest same x y
    | _, _ => false
  -- The closed word reader rejects a free name. Stop at the first
  -- such leaf instead of visiting every path through a shared value.
  unresolved : Expr → Bool
    | .name t => !Core.ByteLiterals.quoted t.text
    | .binary _ x y => unresolved x || unresolved y
    | .unary _ x => unresolved x
    | _ => false
  closed (e : Expr) : Expr := Id.run do
    if unresolved e then return e
    let scope := tables.constants
    unless (StaticWord.isBoolean e (some scope)).toOption == some true do return e
    let .ok value := StaticWord.eval path e.site (StaticWord.plan scope path e) | return e
    return .boolean e.site (value != 0)

/-- Syntax can supply operators within its group. Parentheses and
    disjunction, the lowest-precedence operator, bound its reach. -/
def opaqueGroups? (tokens : Array Token) (splice : Token → Bool) : Option (Array Token) := do
  if !tokens.any splice then return tokens
  let mut stack : List Nat := []
  let mut start := 0
  let mut opaque? := none
  let mut out := #[]
  for t in tokens do
    if splice t then
      if opaque?.isNone then opaque? := some start
    else if t.text == "(" then
      stack := start :: stack
      start := out.size + 1
    else if t.text == ")" || t.text == "||" then
      if opaque? == some start then
        out := (out.extract 0 start).push (openOperand t)
        opaque? := none
      if t.text == "||" then start := out.size + 1
      else
        start ← stack.head?
        stack := stack.tail
    out := out.push t
  if let some first := opaque? then
    guard (first > 0)
    return (out.extract 0 first).push (openOperand out[first-1]!)
  return out

private def Offer.bound? (o : Offer) (levels : List Level) (tables : Family.Scope) (path : String)
    (tokens : Array Token) (i : Nat) : Option (Option String × Expr × Array Token) := do
  let control := FamilyDirective.operation tokens i
  let (key?,start) ← if control == "let" then do
    let (key,c) ← (StaticWord.binder path tokens i).toOption
    -- Syntax can rename a binder. A static input keeps its slot.
    guard (!(tokens.any o.splice (i+1) c.pos))
    some (some key,c.pos)
  else if control == "if" then some (none,i+2) else none
  let ts := tokens.extract start (Rows.stop tokens i)
  guard (ts.any (fun t => t.text matches "&&" | "||" | "==" | "!=") || levels.any (·.value?.isSome))
  -- The operators of a syntax input stay open. Two copies of the
  -- same whole initializer still denote one value in this scope.
  let rhs := if key?.isSome && ts.any o.splice then ts else #[]
  if !rhs.isEmpty then
    for level in levels do
      let some (_,e,other) := level.value? | continue
      if rhs.size != other.size then continue
      let identical := rhs.zip other |>.all fun (x,y) =>
        let input := o.supplied x || o.splice x
        x.text == y.text && input == (o.supplied y || o.splice y) &&
          (!input || sameInput tables x y)
      if identical then return (key?,e,rhs)
  -- An unresolved name cannot pass the constant reader. Its site
  -- still locates the public slot used in the expression.
  let some ts := opaqueGroups? ts o.splice |
    return (key?, .name (openOperand tokens[i]!),rhs)
  -- A rendered private name may still carry its exact hole. Resolve
  -- a prior assignment before marking a supplied input as open.
  let read := fun (key : String) => levels.findSome? fun l =>
    l.value?.bind fun (k,e,_) => if k == key then some e else none
  let lookup := fun (t : Token) => if isOpen t then none else
    (Family.wholeHole? t).bind read <|> read t.text
  let words := ts.map fun t => if o.supplied t && (lookup t).isNone then openOperand t else t
  let args := (rowTemplate words).map renderedName
  let (e,_) ← (Pass.finish (expression <* expect "<eof>")
    {path,tokens := args.push (tokens[i]!.toSite.token "<eof>")}).toOption
  return (key?,reduceTest tables path lookup (sameInput tables) e,rhs)

mutual

def expand (pending : Option RowBinding.Context) (tables : Family.Scope) (path : String) (tokens : Array Token)
    (offer : Option Offer := none) : Except String (Array Token) :=
  let (pending,tokens) := boundInputs pending tables tokens
  if tokens.any (·.text == "static") then walk pending tables path tokens 0 [] #[] offer else
    (issuedNames pending tables path tokens 0 tokens.size).map fun _ => tokens
partial_fixpoint

def walk (pending : Option RowBinding.Context) (tables : Family.Scope) (path : String) (tokens : Array Token) (i : Nat)
    (levels : List Level) (out : Array Token) (offer : Option Offer := none) : Except String (Array Token) := do
  if i+1 ≥ tokens.size then return out.push tokens.back!
  let head := tokens[i]!
  let active := scope i levels
  let removed := (active.head?.map Level.removed).getD 0
  let anchor := {head with column := head.column-removed}
  issuedNames pending tables path tokens i (Rows.stop tokens i)
  if head.text != "static" || !(["for","expand","if","let"].contains (FamilyDirective.operation tokens i) || alternative tokens i) then
    let last := Rows.stop tokens i
    let row ← Elements.row pending i removed tables path (written tokens i last removed)
    walk pending tables path tokens last active (out ++ row) offer
  else
    let parsed := read tables path tokens i (offer.bind fun view =>
      if tokens[i+1]!.text == "for" then some view.cells else none)
    -- A supplied slot may bind another value in the caller. Keep both
    -- arms for that row and evaluate its fixed neighbours normally.
    let both := offer.any fun o =>
      let control := FamilyDirective.operation tokens i
      let test := control == "let" || control == "if"
      parsed.toOption.isNone && (o.openRows || test) ||
        test && (tokens.extract (i+2) (Rows.stop tokens i)).any o.supplied
    let bound? := if both then offer.bind (·.bound? active tables path tokens i) else none
    let decided? : Option Directive := bound?.bind fun (key?,term,_) => do
      let .boolean _ b := term | none
      return key?.elim (.condition (some b)) fun k => .family {names := #[k],rows := #[#[toString b]]}
    let decided? := decided? <|> if both then offer.bind (·.label? path tokens i) else none
    let (kind,first) ← if both then
      pure (decided?.getD (.condition (some true)),Rows.stop tokens i) else parsed
    let body ← area tables path tokens i first
    let retain := offer.any (·.predicates) &&
      (FamilyDirective.operation tokens i == "let" || both && tokens[i+1]!.text == "if")
    let out := if retain then out ++ tokens.extract i first else out
    let both := both && decided?.isNone
    match kind with
    | .condition test =>
      let enabled ← choose path head i levels test
      let value? := bound?.bind fun (name?,e,rhs) => name?.map (·,e,rhs)
      let level := Level.mk head.column (removed+body.shift) body.stop (if both then some false else test) value?
      let pos := if enabled then first else body.stop
      -- A skipped static binding leaves its name open when a later
      -- selector uses it as the digits of a typed or signed cell.
      let offer := offer.map fun o =>
        if FamilyDirective.operation tokens i != "let" then o else
        let name := tokens[i+1]!.text
        {o with cells := fun t => t.text == name || o.cells t}
      walk pending tables path tokens pos (level :: active) out offer
    | .family selection =>
      let selection := retainCopies selection offer
      let source := tokens.extract first body.stop
      let splice := tokens[i+1]!.text != "for"
      let repeated := repeatsCalls tables anchor.line source (splice && selection.rows.size > 1)
      let outer := if selection.rows.size > 1 then copyScope tables anchor.line source else none
      -- A selector consuming the suffix needs only its closing token after expansion.
      let marker := tokens.back!
      let rest := if body.stop+1 ≥ tokens.size then none else some (pending,tokens)
      let rows ← RowBinding.foldM pending i anchor.line first source (body.shift+removed) selection tables out tokens fun acc index bound context => do
        let nested ← expand (some context) tables path (bound.push marker) offer
        return enclose acc anchor splice nested outer index repeated
      rest.elim (.ok (rows.push marker)) fun next => walk next.1 tables path next.2 body.stop active rows offer
partial_fixpoint monotonicity by
  unfold RowBinding.foldM
  repeat' monotonicity
  all_goals cases rest <;> dsimp only [Option.elim] <;> repeat' monotonicity

end

end Static

def expandStatic (tables : Family.Scope) (path : String) (tokens : Array Token) :=
  Static.expand none tables path tokens

end Vive.Surface.Frame.Logical
