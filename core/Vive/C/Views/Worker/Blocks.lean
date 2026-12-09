-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Route
import Vive.C.Views.Comparison
import Vive.C.Views.Iteration.Parser
import Vive.C.Views.Hoisted.Model
import Vive.C.Views.Relocate.Projection
import Vive.C.Views.Copy.Syntax
import Vive.C.Views.Mapping.Parser
import Vive.C.Views.Affine.Parser
import Vive.C.Views.Rectangle.Parser
import Vive.C.Views.Paint.Syntax
import Vive.C.Views.Scan.Path
import Vive.C.Views.Worker.Capacity
import Vive.C.Views.Tiling.Syntax
import Vive.C.Views.Worker.Calculation
import Vive.C.Views.Motion.Syntax
import Vive.C.Views.Seeking.Syntax
import Vive.C.Views.SpanCopy.Syntax
import Vive.C.Views.Lanes.Syntax
import Vive.C.Views.Prefix.Syntax
import Vive.C.Views.Worker.Product
import Vive.C.Views.Packed.Memory
import Vive.C.Scalar.Definitions

/-! Read an individual labeled C worker with mixed word and byte
    parameters. Scalar expressions and branches use the shared
    expression grammar. The octet transfer keeps its actual guard. -/
namespace Vive.C.Views
open Scalar (Expr Place Tokens)

inductive Block where
  | seeking (p : Seeking.Plan)
  | spanCopy (p : SpanCopy.Plan)
  | lanes (p : Lanes.Plan)
  | scan (p : Scan.Plan)
  | copying (p : Copy.Plan)
  | mapping (p : Mapping.Plan)
  | affine (p : Affine.Loop)
  | rectangle (p : Rectangle.Plan)
  | fill (p : Paint.Plan)
  | counted (t : Counted.Loop)
  | tiled (s : Tiling.Strip)
  | mark (t : Hoisted.Set)
  | opening (o : Iteration.Opening)
  | increment (i : Iteration.Increment)
  | preheader (p : Preheader.Dispatch)
  | capacity (c : Capacity)
  | relocate (p : Relocate.Plan)
  | memmove (p : Relocate.Whole)
  | bounded (b : Bounded)
  | gate (t : Ordered)
  | calculation (d : Calculation)
  | product (p : Product)
  | call (site : Call.Site)
  | jump (target : String)
  | borrow (dst src : Place) (target : String)
  | assign (dst : Place) (value : Expr) (target : String)
  | branch (test : Expr) (yes no : String)
  | packed (t : Packed)
  | byte (guard : Option Expr) (transfer : Transfer)
  | ret (success : Bool)
  | equal (dst left right : Place) (target : String)
  | prefixScan (p : Prefix.Plan)
  deriving DecidableEq, Repr

abbrev Worker := Scalar.Worker Block Variable

def Counted.Statement.block : Counted.Statement → Block
  | .jump l => .jump l
  | .assign p x l => .assign p x l
  | .branch c y n => .branch c y n
  | .byte cond_ t => .byte cond_ t
  | .packed t => .packed t

def Counted.Loop.proposal (t : Counted.Loop) (l : String) (b : Counted.Statement) :=
  (t.project l b).block

def uniqueLabels (w : Worker) : Bool :=
  let scope := w.blocks.flatMap fun (_,b) => match b with
    | .tiled s => s.labels
    | .counted t => (t.next :: t.rows.map Prod.fst).map (·.drop 1)
    | _ => []
  scope.isEmpty || decide ((scope ++ w.blocks.map Prod.fst).Nodup)

def Counted.Loop.entries (t : Counted.Loop) := t.rows.map fun (l,b) => (l,t.proposal l b)

private def candidate : Block → Option Counted.Statement
  | .jump l => some (.jump l)
  | .byte g t => some (.byte g t)
  | .branch e y n => some (.branch e y n)
  | .assign d v l => some (.assign d v l)
  | _ => none

def Scan.hint (w : Worker) (p : Scan.Plan) := Scan.infer? (fun l => (w.fetch l).bind candidate) p.body

def Scan.stages (w : Worker) (p : Scan.Plan) :=
  let steps := (Scan.hint w p).elim [] fun c => (c.entries p).map (fun (l,b) => (l,b.block))
  (p.direct,p.plain.block) :: steps

/-- Reserve unnamed positions between surviving numbered locals. No
    C expression can resolve an unnamed position. Each gap accounts for
    at least one destination omitted from a parsed division. -/
def vacantHome : Variable := {name := "",mode := ⟨.word,false⟩}

def positioned (start skipped : Nat) : Vars → Option Vars
  | [] => some []
  | x::xs => do
    guard (x.name.startsWith "s")
    let index ← (x.name.drop 1).toNat?
    let gap := index - start
    guard (start ≤ index && gap ≤ skipped)
    let rest ← positioned (index+1) (skipped-gap) xs
    return List.replicate gap vacantHome ++ x::rest

def omissions (w : Worker) := w.blocks.foldl (fun n (_,b) =>
  match b with
  | .calculation (.division t) => n + t.quotient.isNone.toNat + t.remainder.isNone.toNat
  | _ => n) 0

def arrange (w : Worker) :=
  let budget := omissions w
  let locals := if budget = 0 then w.locals else (positioned w.params.length budget w.locals).getD w.locals
  {w with locals}

private def names (w : Worker) := w.blocks.filterMap fun
  | (_,Block.mark p) => some p.name
  | _ => none

abbrev declared (w : Worker) (flags : List String) :=
  flags.Nodup ∧ (∀ f ∈ flags, f ∉ w.vars.map Variable.name) ∧ names w ⊆ flags

private def bindFlag (flags : List String) : Block → Block
  | .mark p => .mark {p with slot := flags.idxOf p.name}
  | .byte check t => .byte (check.map (Hoisted.bind flags)) t
  | .packed t => .packed {t with refusal := t.refusal.map (fun (e,l) => (Hoisted.bind flags e,l))}
  | b => b

private def bindFlags (w : Worker) :=
  let xs := names w
  let blocks := if xs.isEmpty then w.blocks else w.blocks.map fun (l,b) => (l,bindFlag xs b)
  {w with blocks}

def proposals (w : Worker) : Worker :=
  let w := bindFlags (arrange w)
  let base := w.blocks.map fun (l,b) => match b with
    | .seeking p => (l,Block.seeking {p with head := l})
    | .scan p => (l,Block.scan {p with head := l})
    | .memmove p => (l,Block.memmove {p with fallback := l})
    | b => (l,b)
  let extra := base.flatMap fun (_,b) => match b with
    | .seeking p => [(p.direct,Block.branch p.test p.yes p.no)]
    | .scan p => Scan.stages w p
    | .memmove p => (p.entries (fun l => (w.fetch l).bind candidate) w.blocks.length).map (fun (l,b) => (l,b.block))
    | .counted t => t.entries
    | .tiled s => s.loop.entries
    | _ => []
  {w with blocks := base ++ extra}

namespace Parser
private def relocation (ts : Tokens) : Option (Block × Tokens) :=
  match ts with
  | .symbol "{" :: _ => (Relocate.parse ts).map fun (p,rest) => (.relocate p,rest)
  | .name "if" :: _ => (Relocate.Whole.parse ts).map fun (p,rest) => (.memmove p,rest)
  | _ => none

private def transfer (ts : Tokens) : Option (Block × Tokens) := do
  let simple := Copy.parse ts
  if let some (p,rest) := Mapping.Parser.parse ts then
    if simple.isNone || p.binding.captured.isSome then return (.mapping p,rest)
  simple.map fun (p,rest) => (.copying p,rest)

private def block : Tokens → Option (Block × Tokens)
  | .name dst :: .symbol "=" :: .symbol "&" :: .name src :: .symbol ";" :: ts => do
    let (target,rest) ← Scalar.Parser.jump ts
    return (.borrow (.name dst) (.name src) target,rest)
  | .name "return" :: .name "true" :: .symbol ";" :: ts => some (.ret true,ts)
  | .name "return" :: .name "false" :: .symbol ";" :: ts => some (.ret false,ts)
  | ts => do
    if let some (t,tail) := Ordered.parse ts then return (.gate t,tail)
    if let some (c,tail) := Capacity.parse ts then return (.capacity c,tail)
    if let some code := relocation ts then return code
    if let some (m,tail) := Hoisted.Set.parse ts then return (.mark m,tail)
    if let some (t,tail) := Preheader.Dispatch.parse ts then return (.preheader t,tail)
    if let some (s,tail) := Tiling.Strip.parse ts then return (.tiled s,tail)
    if let some (t,tail) := Counted.Loop.parse ts then return (.counted t,tail)
    if let some (p,tail) := Seeking.parse ts then return (.seeking p,tail)
    if let some (p,tail) := SpanCopy.read ts then return (.spanCopy p,tail)
    if let some (p,tail) := Lanes.read ts then return (.lanes p,tail)
    if let some (p,tail) := Prefix.read ts then return (.prefixScan p,tail)
    if let some (p,tail) := Scan.parse ts then return (.scan p,tail)
    if let some code := transfer ts then return code
    if let some (p,tail) := Affine.Parser.parse ts then return (.affine p,tail)
    if let some (p,tail) := Rectangle.Parser.parse ts then return (.rectangle p,tail)
    if let some (p,tail) := Paint.parse ts then return (.fill p,tail)
    if let some (op,rest) := Counted.Statement.bytes ts then return (op.block,rest)
    if let some (site,tail) := Call.Parser.call ts then return (.call site,tail)
    if let some (b,tail) := Bounded.parse ts then return (.bounded b,tail)
    if let some (f,tail) := Scalar.Parser.fragment ts then
      if let some op := Counted.Statement.scalar f then return (op.block,tail)
      if let some d := Calculation.read f then return (.calculation d,tail)
      if let some prod := Product.read f then return (.product prod,tail)
    if let some code := comparison Block.equal ts then return code
    let (f,tail) ← Floating.Parser.fragment ts
    return (.calculation (.numeric f),tail)

/-- Each block ends in a jump or return. Further statements before
    the next label occupy unreachable positions in the function. -/
private def unlabeled : Nat → Tokens → Tokens
  | 0,ts => ts
  | _+1,.name label :: .symbol ":" :: rest => .name label :: .symbol ":" :: rest
  | n+1,ts => match block ts with
    | some (_,rest) => unlabeled n rest
    | none => ts

def labeled (ts : Tokens) : Option (Block × Tokens) := do
  let (b,rest) ← block ts
  return (b,unlabeled rest.length rest)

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
    let (head,rest) ← labeled source
    let scope := (label.splitOn "_").headD ""
    guard (label == scope ++ "_entry")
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

def skip (ts : Tokens) := unlabeled ts.length ts

/-- The emitter negates the test when it places the exit jump first. -/
def header : Block → Block
  | .branch (.unary .logicalNot e) no yes => .branch e yes no
  | b => b

def transfer (enclosing : List String) : Tokens → Option (Block × Tokens)
  | .name "continue" :: .symbol ";" :: rest => do
    return (.jump (← enclosing.head?),skip rest)
  | ts => labeled ts

/-- A bare for loop begins at its label. Each continue in its
    lexical scope transfers to that label. Every parsed label
    includes a complete control transfer. -/
def rows : Nat → List String → Tokens → Option (List (String × Block))
  | _,[],[.symbol "}"] => some []
  | n+1,_::outer,.symbol "}" :: rest => rows n outer (skip rest)
  | n+1,scope,.name l :: .symbol ":" :: ts => do
    guard (Scalar.Lexer.identifier l)
    match Motion.region l ts <|> Iteration.region l ts with
    | some (region,tail) => return region ++ (← rows n scope (skip tail))
    | none =>
      match Scalar.Parser.loopHeader? ts with
      | some body =>
        let (b,tail) ← transfer (l::scope) body
        return (l,header b) :: (← rows n (l::scope) tail)
      | none =>
        let (b,tail) ← transfer scope ts
        return (l,b) :: (← rows n scope tail)
  | _,_,_ => none

end Forever

def contents (_ : Vars) (ts : Tokens) : Option (Scalar.Parser.Contents Block Variable) :=
  (Forever.rows ts.length [] ts).map ([],·)

def worker (text : String) : Option Worker := Scalar.Parser.readFunction declarations contents text Floating.Parser.expandLimits Packed.tokens
end Parser

abbrev Definition := Scalar.Worker.DefinitionWith Parser.worker
def locate := Scalar.Worker.locateWith Parser.worker

structure Frame where
  label : String
  slots : Slots
  heap : Heap

inductive Status where
  | running (f : Frame)
  | returned (ok : Bool) (slots : Slots) (heap : Heap)
  | undefined

def enabled (get : Scalar.Lookup) (guard : Option Expr) := match guard with
  | none => some true
  | some e => test get e

def access (vars : Vars) (guard : Option Expr) (t : Transfer) (s : Slots) (m : Heap) : Option Frame := do
  let get := lookup vars s
  unless ← enabled get guard do return ⟨← t.failure,s,m⟩
  let i ← value get t.index
  match t.action with
  | .load dst =>
    let view ← getView vars s t.view
    let b ← view.load? m i
    return ⟨t.success,← putWord vars s dst b.toUInt64,m⟩
  | .store val =>
    let view ← getView vars s t.view true
    let byte := (← value get val).toUInt8
    return ⟨t.success,s,← view.store? m i byte⟩

def Packed.arg (t : Packed) (get : Scalar.Lookup) (offset : UInt64) : Option (Option UInt64) :=
  match t.action with
  | .load _ => some none
  | .store x => (value (locals get offset none) x).map some

def Packed.apply (t : Packed) (profile : ByteIO.Host) (vars : Vars) (s : Slots) (m : Heap)
    (offset : UInt64) (arg : Option UInt64) : Option Frame := do
  match t.action with
  | .load dst =>
    let view ← getView vars s t.view
    let n ← Packed.load profile view m offset t.displacement t.layout
    return ⟨t.success,← putWord vars s dst (n <<< t.shift.toUInt64),m⟩
  | .store _ =>
    let view ← getView vars s t.view true
    return ⟨t.success,s,← Packed.store profile view m offset t.displacement t.layout (← arg)⟩


def packed (profile : ByteIO.Host) (vars : Vars) (s : Slots) (m : Heap) (t : Packed) : Option Frame := do
  let get := lookup vars s
  let offset ← value get t.index
  let arg ← t.arg get offset
  match ← Packed.failure t.refusal (Packed.locals get offset arg) with
  | some label => return ⟨label,s,m⟩
  | none => t.apply profile vars s m offset arg
def Numeric.form : Block → Option Floating.Fragment
  | .assign dst e next => some ⟨none,dst,.integer e,next⟩
  | .calculation (.guarded g) => some ⟨some (g.condition,g.refusal),g.dst,.integer g.expr,g.finish⟩
  | .calculation (.numeric f) => some f
  | _ => none

def Block.eval (vars : Vars) (s : Slots) (m : Heap) (b : Block) (host : ByteIO.Host := Packed.portable) : Option Status := do
  match b with
  | .gate t => return .running ⟨← t.choose (lookup vars s),s,m⟩
  | .seeking _ | .prefixScan _ | .spanCopy _ | .lanes _ | .scan _ | .copying _ | .mapping _ | .affine _ | .rectangle _ | .fill _ | .capacity _ | .preheader _ | .opening _ | .mark _ | .increment _ | .relocate _ | .memmove _ | .bounded _ | .call _ | .tiled _ | .counted _ | .product _ | .calculation _ => none
  | .ret ok => return .returned ok s m
  | .jump l => return .running ⟨l,s,m⟩
  | .borrow dst src l => return .running ⟨l,← capture vars s dst src,m⟩
  | .equal p left right l =>
    let same ← equalBytes m (← getView vars s left) (← getView vars s right)
    return .running ⟨l,← putWord vars s p (if same then 1 else 0),m⟩
  | .assign p e l =>
    let n ← value (lookup vars s) e
    return .running ⟨l,← putWord vars s p n,m⟩
  | .branch e y n =>
    let ok ← test (lookup vars s) e
    return .running ⟨if ok then y else n,s,m⟩
  | .packed t => return .running (← Views.packed host vars s m t)
  | .byte guard t => return .running (← access vars guard t s m)

def step (w : Worker) (current : Frame) (host : ByteIO.Host := Packed.portable) : Status :=
  ((w.fetch current.label).bind (fun b => Block.eval w.vars current.slots current.heap b host)).getD .undefined

def run (w : Worker) (fuel : Nat) (f : Frame) : Status := match fuel with
  | 0 => .running f
  | n+1 => match step w f with
    | .running next => run w n next
    | result => result

def initial (w : Worker) (args : Slots) (heap : Heap) : Frame :=
  ⟨w.entry,inherit args ++ Array.replicate w.locals.length none,heap⟩

def runWorker (text : String) (fuel : Nat) (args : Slots) (heap : Heap) : Status :=
  match Parser.worker text with
  | none => .undefined
  | some w => run w fuel (initial w args heap)

end Vive.C.Views
