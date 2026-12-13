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
private def relocation (ts : Tokens) : Option (Block × Tokens) :=
  match ts with
  | .symbol "{" :: _ => (Relocate.parse ts).map fun (p,rest) => (.relocate p,rest)
  | .name "if" :: _ => (Relocate.Whole.parse ts).map fun (p,rest) => (.memmove p,rest)
  | _ => none

private def grouped (ts : Tokens) : Option (Block × Tokens) := do
  let (w,offset,ts) ← Lanes.window ts
  if let some (p,tail) := SpanCopy.read w offset ts then return (.spanCopy p,tail)
  guard offset.isNone
  if let some (p,tail) := Lanes.read w ts then return (.lanes p,tail)
  let (p,tail) ← Prefix.read w ts
  return (.prefixScan p,tail)

private def block : Tokens → Option (Block × Tokens)
  | .name dst :: .symbol "=" :: .symbol "&" :: .name src :: .symbol ";" :: ts => do
    let (target,rest) ← Scalar.Parser.jump ts
    return (.borrow (.name dst) (.name src) target,rest)
  | .name "return" :: .name "true" :: .symbol ";" :: ts => some (.ret true,ts)
  | .name "return" :: .name "false" :: .symbol ";" :: ts => some (.ret false,ts)
  | ts => readOperation ts
where
  readOperation (ts : Tokens) : Option (Block × Tokens) := do
    if let some (t,tail) := Ordered.parse ts then return (.gate t,tail)
    if let some (c,tail) := Capacity.parse ts then return (.capacity c,tail)
    if let some code := relocation ts then return code
    if let some (m,tail) := Hoisted.Set.parse ts then return (.mark m,tail)
    if let some (t,tail) := Preheader.Dispatch.parse ts then return (.preheader t,tail)
    if let some (s,tail) := Tiling.Strip.parse ts then return (.tiled s,tail)
    if let some (t,tail) := Counted.Loop.parse ts then return (.counted t,tail)
    if let some (p,tail) := Seeking.parse ts then return (.seeking p,tail)
    if let some code := grouped ts then return code
    if let some (p,tail) := Scan.parse ts then return (.scan p,tail)
    if let some (p,tail) := Mapping.Parser.parse ts then return (.mapping p,tail)
    if let some (p,tail) := Affine.Parser.parse ts then return (.affine p,tail)
    if let some (p,tail) := Rectangle.Parser.parse ts then return (.rectangle p,tail)
    if let some (p,tail) := Paint.parse ts then return (.fill p,tail)
    if let some (op,rest) := Counted.Statement.bytes ts then return (op.block,rest)
    if let some (b,y,n,tail) := Call.Parser.byteWindow ts then return (.window b y n,tail)
    if let some (site,tail) := Call.Parser.call ts then return (.call site,tail)
    if let some (b,tail) := Bounded.parse ts then return (.bounded b,tail)
    if let some (f,tail) := Scalar.Parser.fragment ts then
      if let some op := Counted.Statement.scalar f then return (op.block,tail)
      if let some d := Calculation.read f then return (.calculation d,tail)
      if let some prod := Product.read f then return (.product prod,tail)
    if let some (.outer dst,.symbol "=" :: expr) := Scalar.Parser.object {} ts then
      if let some (.borrow false src,.symbol ";" :: rest) := Call.Parser.operand expr then
        let (label,tail) ← Scalar.Parser.jump rest
        return (.window ⟨dst,false,src,none⟩ label label,tail)
    if let some code := comparison Block.equal ts then return code
    let (f,tail) ← Floating.Parser.fragment ts
    return (.calculation (.numeric f),tail)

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

private def body (scope : String) (len : Nat) : Nat → Tokens → Option (List (String × Block) × Tokens)
  | fuel+1,.name label :: .symbol ":" :: ts => do
    if label == scope ++ "_motion_advance" then
      let .symbol ";" :: tail := ts | none
      let (batch,.symbol "}" :: after_) ← Views.Motion.increment scope len tail | none
      return ([(label,.calculation (.batch batch))],after_)
    guard (label.startsWith (scope ++ "_motion_lap_") && Scalar.Lexer.identifier label)
    let (b,rest) ← labeled ts
    let (tail,after_) ← body scope len fuel rest
    return ((label,consumption scope len b)::tail,after_)
  | _,_ => none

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

private def initialLap (scope : String) : Nat → Tokens → Option (List (String × Block) × Tokens)
  | fuel+1,ts@(.name l :: .symbol ":" :: rest) => do
    if l == scope ++ "_motion_init" then return ([],ts)
    guard (l.startsWith (scope ++ "_motion_first_") && Scalar.Lexer.identifier l)
    let (b,tail) ← labeled rest
    let (rows,ts) ← initialLap scope fuel tail
    return ((l,redirect scope b) :: rows,ts)
  | _,_ => none

private def prefixRows (scope entry : String) (head : Block) (ts : Tokens) :
    Option (List (String × Block) × String × Tokens) := do
  let init := scope ++ "_motion_init"
  if let .jump dst := head then
    if dst.startsWith (scope ++ "_motion_first_") then
      let (first,tail) ← initialLap scope ts.length ts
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
    let (rows,tail) ← body scope batch.count rest.length rest
    return (first ++ (name,.calculation (.batch batch)) :: rows,tail)
  | _ => none

end Motion

namespace Iteration

private def expression (names : List String) : Expr → Expr
  | x@(.load (.outer (.name k))) => (names.idxOf? k).elim x Views.Iteration.place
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
    let (body,rest) ← Views.Iteration.parse labeled ts
    if (Counted.Loop.parse ts).isSome then none
    else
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

/-- An assignment from a declared byte descriptor copies the complete
    struct. Keep scalar expressions on the ordinary assignment path. -/
def descriptor (vars : Vars) : Block → Block
  | b@(.assign dst (.load (.outer src)) label) =>
    match (index? vars src).bind (vars[·]?) with
    | some {mode := {kind := .bytes edit, ..}, ..} => .window ⟨dst,edit,src,none⟩ label label
    | _ => b
  | b => b

/-- A bare for loop begins at its label. Each continue in its
    lexical scope transfers to that label. Every parsed label
    includes a complete control transfer. -/
def rows (vars : Vars) : Nat → List String → Tokens → Option (List (String × Block))
  | _,[],[.symbol "}"] => some []
  | n+1,_::outer,.symbol "}" :: rest => rows vars n outer (skip rest)
  | n+1,scope,.name l :: .symbol ":" :: ts => do
    guard (Scalar.Lexer.identifier l)
    match Motion.region l ts <|> Iteration.region l ts with
    | some (region,tail) => return region ++ (← rows vars n scope (skip tail))
    | none =>
      match Scalar.Parser.loopHeader? ts with
      | some body =>
        let (b,tail) ← transfer (l::scope) body
        return (l,header (descriptor vars b)) :: (← rows vars n (l::scope) tail)
      | none =>
        let (b,tail) ← transfer scope ts
        return (l,descriptor vars b) :: (← rows vars n scope tail)
  | _,_,_ => none

end Forever

def contents (vars : Vars) (ts : Tokens) : Option (Scalar.Parser.Contents Block Variable) :=
  (Forever.rows vars ts.length [] ts).map ([],·)

def worker (text : String) : Option Worker := Scalar.Parser.readFunction declarations contents text Floating.Parser.expandLimits Packed.tokens
end Parser

abbrev Definition := Scalar.Worker.DefinitionWith Parser.worker
def locate := Scalar.Worker.locateWith Parser.worker

def runWorker (text : String) (fuel : Nat) (args : Slots) (heap : Heap) : Status :=
  match Parser.worker text with
  | none => .undefined
  | some w => run w fuel (initial w args heap)

end Vive.C.Views
