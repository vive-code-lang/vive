-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Definitions
import Vive.C.Views.Affine.Parser
import Vive.C.Views.Iteration.Parser
import Vive.C.Views.Mapping.Parser
import Vive.C.Views.Motion.Syntax
import Vive.C.Views.Rectangle.Parser
import Vive.C.Views.Worker.Blocks

/-! Read an individual labeled C worker with mixed word and byte
    parameters. Scalar expressions and branches use the shared
    expression grammar. The octet transfer keeps its actual guard. -/
namespace Vive.C.Views
open Scalar (Expr Place Tokens)

namespace Parser
private def grouped : Read Block := do
  let (w,offset) ← Lanes.window
  (Block.spanCopy <$> SpanCopy.read w offset) <|> do
    guard offset.isNone
    (Block.lanes <$> Lanes.read w) <|> (Block.prefixScan <$> Prefix.read w)

private def prelude : Read Block
  | ts@(.symbol "{" :: _) => ([
      Block.relocate <$> Relocate.parse,
      Block.preheader <$> Preheader.Dispatch.parse, Block.tiled <$> Tiling.Strip.parse,
      Block.counted <$> Counted.Loop.parse, Block.seeking <$> Seeking.parse, grouped,
      Block.scan <$> Scan.parse, Block.affine <$> Affine.Parser.parse,
      Block.rectangle <$> Rectangle.Parser.parse, Block.fill <$> Paint.parse
    ] : List (Read Block)).findSome? (· ts)
  | ts@(.name "if" :: _) =>
    ((Block.memmove <$> Relocate.Whole.parse) <|> grouped <|> (Block.mapping <$> Mapping.Parser.parse)) ts
  | _ => none

private def block : Tokens → Option (Block × Tokens)
  | .name dst :: .symbol "=" :: .symbol "&" :: .name src :: .symbol ";" :: ts => do
    let (target,rest) ← Scalar.Parser.jump ts
    return (.borrow (.name dst) (.name src) target,rest)
  | .name "return" :: .name "true" :: .symbol ";" :: ts => some (.ret true,ts)
  | .name "return" :: .name "false" :: .symbol ";" :: ts => some (.ret false,ts)
  | ts => readOperation ts
where
  readOperation (ts : Tokens) : Option (Block × Tokens) := do
    let scalar := Scalar.Parser.fragment ts
    if let some (f,tail) := scalar then
      if let some t := Scalar.Fields.read f then return (.compound (.move t false),tail)
      if let some op := Counted.Statement.scalar f then return (op.block,tail)
      if let some d := Calculation.read f then return (.calculation d,tail)
      if let some prod := Product.read f then return (.product prod,tail)
    if let some code := prelude ts then return code
    if let some (op,rest) := Counted.Statement.bytes ts then return (op.block,rest)
    if let some (b,y,n,tail) := Call.Parser.byteWindow ts then return (.window b y n,tail)
    if let some (t,tail) := Compound.readClean ts then return (.compound t,tail)
    if let some (site,tail) := Call.Parser.call ts then return (.call site,tail)
    if let some (.outer dst,.symbol "=" :: expr) := Scalar.Parser.object {} ts then
      if let some (.borrow false src,.symbol ";" :: rest) := Call.Parser.operand expr then
        let (label,tail) ← Scalar.Parser.jump rest
        return (.window ⟨dst,false,src,none⟩ label label,tail)
    if let some code := comparison Block.equal ts then return code
    if let some (f,tail) := Floating.Parser.fragment ts then return (.calculation (.numeric f),tail)
    let (f,tail) ← scalar
    return (.calculation (.checked (← Scoped.read f)),tail)

/-- Each block ends in a jump or return. Further statements before
    the next label occupy unreachable positions in the function. -/
private def unlabeled : Fuel → Tokens → Tokens
  | .done,ts => ts
  | .more _,ts@(.name _ :: .symbol ":" :: _) => ts
  | .more next,ts => match block ts with
    | some (_,rest) => unlabeled (next ()) rest
    | none => ts

def Forever.skip (ts : Tokens) := unlabeled (.length ts) ts

def labeled (ts : Tokens) : Option (Block × Tokens) := do
  let (b,rest) ← block ts
  return (b,Forever.skip rest)

namespace Motion

private def consumption (scope : String) (len : Nat) : Block → Block
  | b@(.assign dst (.load (.outer key)) next) =>
    if Views.Motion.declared scope len key then .calculation (.saved ⟨dst,key,next⟩) else b
  | b => b

private def segment (stem : String) (prepare : Block → Block) : Read (List (String × Block)) :=
  Read.many fun
    | .name l :: .symbol ":" :: rest => do
      guard (l.startsWith stem && Scalar.Lexer.identifier l)
      let (b,tail) ← labeled rest
      return ((l,prepare b),tail)
    | _ => none

/-- The first-lap form initializes the caches before the original
    head. Use a distinct internal name for this point, since a
    guarded initialization starts at the instruction after the head. -/
def destination (scope label : String) :=
  if label == scope ++ "_motion_init" then scope ++ "_@seed_motion_init" else label

def redirect (scope : String) : Block → Block
  | .jump l => .jump (destination scope l)
  | .branch c y n => .branch c (destination scope y) (destination scope n)
  | .assign p e l => .assign p e (destination scope l)
  | b => b

private def prefixRows (scope entry : String) (head : Block) (ts : Tokens) :
    Option (List (String × Block) × String × Tokens) := do
  let init := scope ++ "_motion_init"
  if let .jump dst := head then
    let stem := scope ++ "_motion_first_"
    if dst.startsWith stem then
      let (first,tail) ← segment stem (redirect scope) ts
      let some (key,b) := first.head? | none
      guard (key == dst)
      return ((entry,b) :: first,destination scope init,tail)
  return ([(entry,head)],init,ts)

def region (label : String) : Tokens → Option (List (String × Block) × Tokens)
  | .symbol "{" :: source => do
    let scope := (label.splitOn "_").headD ""
    guard (label == scope ++ "_entry")
    let (head,rest) ← labeled source
    let (first,name,.name init :: .symbol ":" :: .symbol ";" :: ts) ← prefixRows scope label head rest | none
    guard (init == scope ++ "_motion_init")
    let (batch,rest) ← Views.Motion.initial scope ts
    let (rows,.name last :: .symbol ":" :: .symbol ";" :: ts) ←
      segment (scope ++ "_motion_lap_") (consumption scope batch.count) rest | none
    guard (last == scope ++ "_motion_advance")
    let (steps,.symbol "}" :: tail) ← Views.Motion.increment scope batch.count ts | none
    return (first ++ (name,.calculation (.batch batch)) :: (rows ++ [(last,.calculation (.batch steps))]),tail)
  | _ => none

end Motion

namespace Iteration

private def expression (names : List String) : Expr → Expr
  | x@(.load (.outer (.name k))) => (names.idxOf? k).elim x Views.Iteration.place
  | .binary op a b => .binary op (expression names a) (expression names b)
  | x => x

private def bind_ (names : List String) : Block → Block
  | .assign p x l => .assign p (expression names x) l
  | .packed t => .packed {t with index := expression names t.index}
  | .byte check t => .byte check {t with index := expression names t.index}
  | b => b

private def inside (t : Views.Iteration.Body Block) (label : String) (b : Block) : Option (String × Block) := do
  if label == t.init.gate.yes then
    let .jump target := b | none
    return (label,.branch Views.Iteration.clock target t.exit)
  if let .jump dst := b then
    if dst == t.next then return (label,.increment ⟨Views.Iteration.steps t.init.locals,t.init.gate.yes⟩)
  return (label,bind_ (Views.Iteration.names t.init.locals) b)

def region (label : String) : Tokens → Option (List (String × Block) × Tokens)
  | ts@(.symbol "{" :: .name "uint64_t" :: _) => do
    if let some (loop,rest) := Counted.Loop.parse ts then return ([(label,.counted loop)],rest)
    let (body,rest) ← Views.Iteration.parse labeled ts
    let rows ← body.rows.mapM fun (l,b) => inside body l b
    return ((label,.opening body.init)::rows,rest)
  | _ => none
end Iteration

namespace Forever

/-- The emitter negates the test when it places the exit jump first. -/
def header : Block → Block
  | .branch (.unary .logicalNot e) no yes => .branch e yes no
  | b => b

def transfer (enclosing : List String) : Tokens → Option (Block × Tokens)
  | .name "continue" :: .symbol ";" :: rest => do
    return (.jump (← enclosing.head?),skip rest)
  | ts => labeled ts

/-- Resolve a bare assignment by the declared C types. A Boolean
    or nominal object can only copy directly to the same type. -/
def descriptor (vars : Vars) : Block → Block
  | b@(.assign dst (.load (.outer src@(.field _ "tag"))) label) =>
    if (word? vars dst).isSome then .compound (.copy dst src label) else b
  | b@(.assign dst (.load (.outer src)) label) =>
    match (index? vars src).bind (vars[·]?) with
    | some {mode := {kind := .bytes edit, ..}, ..} => .window ⟨dst,edit,src,none⟩ label label
    | some v =>
      if (v.mode.kind matches .flag | .aggregate) &&
          ((index? vars dst).bind (vars[·]?)).any (fun w => w.mode.kind == v.mode.kind && w.alias == v.alias)
      then .compound (.copy dst src label) else b
    | _ => b
  | b => b

/-- A bare for loop begins at its label. Each continue in its
    lexical scope transfers to that label. Every parsed label
    includes a complete control transfer. -/
def rows (vars : Vars) : Nat → List String → Tokens → Option (List (String × Block)) :=
  go []
where
  go (rev : List (String × Block)) : Nat → List String → Tokens → Option (List (String × Block))
    | _,[],[.symbol "}"] => some rev.reverse
    | n+1,_::outer,.symbol "}" :: rest => go rev n outer (skip rest)
    | n+1,scope,.name l :: .symbol ":" :: ts => do
      guard (Scalar.Lexer.identifier l)
      match Motion.region l ts <|> Iteration.region l ts with
      | some (region,tail) => go (region.reverse ++ rev) n scope (skip tail)
      | none =>
        match Scalar.Parser.loopHeader? ts with
        | some body =>
          let (b,tail) ← transfer (l::scope) body
          go ((l,header (descriptor vars b))::rev) n (l::scope) tail
        | none =>
          let (b,tail) ← transfer scope ts
          go ((l,descriptor vars b)::rev) n scope tail
    | _,_,_ => none

end Forever

def contents (vars : Vars) (ts : Tokens) : Option (Scalar.Parser.Contents Block Variable) :=
  (Forever.rows vars ts.length [] ts).map ([],·)

def worker (text : String) : Option Worker := Scalar.Parser.readFunction declarations contents text Packed.tokens
end Parser

end Vive.C.Views
