-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Signature
import Vive.C.Callback.Workers.Storage
import Vive.C.Scalar.Worker.Parser
import Vive.C.TranslationUnit

/-! Reparse complete C definitions. Local declarations allocate independent objects, and pointer uses resolve to their referents. A drop call is a no-op only when the supplied unit contains its matching empty function. All three signed exits must use the status returned by that call. -/
namespace Vive.C.Callback.Workers

open Scalar (Tokens)
namespace Parser

def read (vars : Frame) (p : Scalar.Place) : Option Term := do
  if let .field base "len" := p then
    let view ← object vars base
    guard (view.shape == .bytes)
    return .length view.start
  let src ← object vars p
  guard (src.shape == .word)
  return .cell src.start

def term (vars : Frame) : Scalar.Expr → Option Term
  | .literal ty (.ofNat n) => do
    guard (ty == .u64 && n < 2^64)
    return .word n.toUInt64
  | .load (.outer p) => read vars p
  | .binary .add a b => do return .plus (← term vars a) (←term vars b)
  | .binary .mul a b => do return .times (← term vars a) (←term vars b)
  | _ => none

def assignment (vars : Frame) (action : Scalar.Action) : Option Assignment := do
  let .assign (.outer dst) rhs := action | none
  let out ← object vars dst
  guard out.mutable_
  if out.shape == .unused && rhs == .literal .int 0 then return (out.start,.word 0)
  if let .record alias 1 := out.shape then
    let .load (.outer address) := rhs | none
    let src ← object vars address
    guard (src.shape == .record alias 1)
    return (out.start,.cell src.start)
  guard (out.shape == .word)
  return (out.start,←term vars rhs)

def copies (dst src : Nat) (shape : Shape) := (List.range shape.width).map fun i => (dst+i,Term.cell (src+i))

private def assignments (vars : Frame) (action : Scalar.Action) : Option (List Assignment) := do
  if let some single := assignment vars action then return [single]
  let .assign (.outer p) (.load (.outer q)) := action | none
  let dst ← object vars p
  let src ← object vars q
  guard (dst.mutable_ && dst.shape == src.shape && (dst.shape matches .buffer | .aggregate .. | .whole ..))
  return copies dst.start src.start dst.shape

def fragment (vars : Frame) (f : Scalar.Fragment) : Option Block := do
  guard f.declarations.isEmpty
  if let [.branch (.binary op a b) yes] := f.body then
    let p ← match op with | .lt => some Predicate.lt | .le => some Predicate.le | .eq => some Predicate.eq | _ => none
    return .branch p (←term vars a) (←term vars b) yes f.next
  return .set (← f.body.mapM (assignments vars)).flatten f.next

def call (vars : Frame) (s : Scalar.Invocation) (fault : Option String) : Option Block := do
  let slots ← s.args.mapM (actual vars)
  guard (separate slots)
  return .call ⟨⟨s.symbol,slots,s.yes,s.no⟩,fault,none⟩

private def locals : Tokens → List Formal × Tokens
  | .name ty :: .name id :: .symbol ";" :: tail =>
    if Scalar.Lexer.identifier id && ty != "goto" then
      let (vs,rest) := locals tail
      (⟨⟨ty,false,false⟩,id⟩::vs,rest)
    else ([],.name ty :: .name id :: .symbol ";" :: tail)
  | ts => ([],ts)

def declarations (faults : Bool) : Scalar.Parser.Declarations Formal where
  signature := fun ts => do
    let ts ← Scalar.Header.consume (if faults then "int" else "bool") ts
    Scalar.Parser.functionHeadWith (Callback.Parser.formal true) ts
  locals
  name := Formal.name

private def ret (faults : Bool) : Tokens → Option (Block × Tokens)
  | .name "return" :: .name "true" :: .symbol ";" :: ts => some (.ret .success,ts)
  | .name "return" :: .name "false" :: .symbol ";" :: ts => some (.ret .failure,ts)
  | .name "return" :: .symbol "-" :: .number 1 :: .symbol ";" :: ts =>
    if faults then some (.ret .fault,ts) else none
  | _ => none

private def drop? (l : Layout) (vars : Frame) (ts : Tokens) : Option Tokens := do
  let (sym,[arg],.symbol ";" :: rest) ← Scalar.Parser.callHead ts | none
  let ⟨⟨.record alias _,true⟩,_⟩ ← actual vars arg | none
  guard (l.drops.lookup sym == some alias)
  return rest

private def exceptional (vars : Frame) (vs : List Formal) (ts : Tokens) : Option (Block × Tokens) := do
  let .symbol "{" :: .name "int" :: .name id :: .symbol "=" :: ts := ts | none
  let (target,slots,.symbol ";" :: tail) ← Scalar.Parser.callHead ts | none
  guard (Scalar.Lexer.identifier id && target != id && !(vs.map Formal.name).contains id)
  let (yes,no,fault,.symbol "}" :: rest) ← Scalar.Parser.signedJumps id tail | none
  return (←call vars ⟨target,slots,yes,no⟩ (some fault),rest)

private def address (vars : Frame) (ts : Tokens) : Option (Block × Tokens) := do
  let (.outer p,.symbol "=" :: .symbol "&" :: tail) ← Scalar.Parser.object {} ts | none
  let dst ← object vars p
  let .ref _ (.record name) := dst.shape | none
  guard dst.mutable_
  let (.outer p,.symbol ";" :: tail) ← Scalar.Parser.object {} tail | none
  let src ← object vars p
  guard (src.shape == .record name 1)
  let (next,rest) ← Scalar.Parser.jump tail
  return (.borrow dst.start src.start next,rest)

private def emptyTest (ts : Tokens) : Option (Scalar.Place × String × Tokens) := do
  let .name "if" :: .symbol "(" :: tail := ts | none
  let (e,.symbol ")" :: rest) ← Scalar.Parser.expression {} tail | none
  let .unary .logicalNot (.binary .lt x (.load (.outer (.field p "len")))) := e | none
  guard (x == Scalar.Expr.literal .u64 0)
  let (no,tail) ← Scalar.Parser.jump rest
  return (p,no,tail)

private def first (vars : Frame) (ts : Tokens) : Option (Block × Tokens) := do
  let (p,no,tail) ← emptyTest ts
  let slice ← object vars p
  guard (slice.shape == .slice)
  let (.outer dst,rest) ← Scalar.Parser.object {} tail | none
  let out ← object vars dst
  let .ref _ .word := out.shape | none
  guard out.mutable_
  let rest ← Scalar.Header.consume "= &((const uint64_t *)" rest
  let (.outer (.field data "data"),tail) ← Scalar.Parser.object {} rest | none
  guard (data == p)
  let rest ← Scalar.Header.consume ")[UINT64_C(0)];" tail
  let (yes,tail) ← Scalar.Parser.jump rest
  return (.head out.start slice.start yes no,tail)

private def block (l : Layout) (faults : Bool) (vs : List Formal) (vars : Frame) (ts : Tokens) :
    Option (Block × Tokens) := do
  let ts := (drop? l vars ts).getD ts
  if let some out := ret faults ts then return out
  if let some out := address vars ts then return out
  if let some out := first vars ts then return out
  if let some out := exceptional vars vs ts then return out
  if let some (s,rest) := Scalar.Parser.invocation ts then return (← call vars s none,rest)
  let (f,rest) ← Scalar.Parser.fragment ts
  return (←fragment vars f,rest)

/-- Prepare a specialized label reader from the declarations and their
    physical cells once for the whole worker. -/
abbrev Extension := List Formal → Frame → Option (Scalar.TokenReader Block)

def fromTokens (l : Layout) (ts : Tokens) (extend : Extension) : Option Code := do
  let .name "static" :: .name "inline" :: .name retTy :: _ := ts | none
  let exceptional := retTy == "int"
  let decls := declarations exceptional
  let start ← Scalar.Parser.beginning (fun _ rest => some ((),rest)) decls ts
  let vs := start.args ++ start.locals
  let frame ← allocate l 0 vs
  let plain := block l exceptional vs frame
  let read := match extend vs frame with
    | none => plain
    | some extra => fun t => extra t <|> plain t
  let entries := Scalar.Parser.labelled (fun _ => read)
  let (w,_) ← Scalar.Parser.readBody decls.name entries ts start
  return ⟨w,←modes l w.params,frame.extent,exceptional⟩

def parse (l : Layout) (text : String) : Option Code := do
  fromTokens l (←Scalar.Lexer.functionTokens text) (fun _ _ => none)

end Parser

def program (u : TranslationUnit) := u.definitions.filterMap (Parser.parse (layout u.declarations))

theorem definition {u : TranslationUnit} (h : find (program u) id_ = some w) :
    ∃ text ∈ u.definitions, Parser.parse (layout u.declarations) text = some w := by
  exact List.mem_filterMap.mp (List.mem_of_find?_eq_some h)

end Vive.C.Callback.Workers
