-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Statements

namespace Vive.Surface.Elaboration

private def word (x : Int) : UInt64 := (x % (2^64 : Int)).toNat.toUInt64

private def interpret (n : UInt64) (signed : Bool) : Int :=
  if signed && n.toNat >= 2^63 then Int.ofNat n.toNat - 2^64 else Int.ofNat n.toNat

private def evaluate (path : String) (t : Token) (a b : Int) (signed : Bool) : Except String Int := do
  let truth := fun v : Bool => if v then (1 : Int) else 0
  let bits := fun (v : UInt64) => interpret v signed
  match t.text with
  | "+" => return a+b | "-" => return a-b | "*" => return a*b
  | "+%" => return bits (word a + word b)
  | "-%" => return bits (word a - word b)
  | "*%" => return bits (word a * word b)
  | "/" | "%" =>
    if b == 0 then failAt path t.toSite "S_CONSTANT" "constant division/remainder requires a nonzero divisor"
    return if t.text == "/" then Int.tdiv a b else a-b*(Int.tdiv a b)
  | "&" => return bits (word a &&& word b)
  | "|" => return bits (word a ||| word b)
  | "^" => return bits (word a ^^^ word b)
  | "<<" | ">>" =>
    if b < 0 || b >= 64 then failAt path t.toSite "S_CONSTANT" "constant shift count must be within 0..63"
    if t.text == "<<" then
      if a > Int.ofNat ((UInt64.size-1) >>> b.toNat) then failAt path t.toSite "S_CONSTANT" "constant left shift loses unsigned word bits"
      return a*2^b.toNat
    return a / 2^b.toNat
  | "<" => return truth (a<b) | ">" => return truth (a>b)
  | "<=" => return truth (a<=b) | ">=" => return truth (a>=b)
  | "==" => return truth (a==b) | "!=" => return truth (a != b)
  | "&&" => return truth (a != 0 && b != 0) | _ => return truth (a != 0 || b != 0)

structure Constants where
  path : String
  types : TypeEnv
  stored : Std.HashSet (Nat × Nat)
  exprs : SiteMap ExprInfo
  binder? : Option Ty := none
  needs : NumericRequirements := {}

namespace Constants

abbrev Fold := Pass Constants

/-- Negative operands use signed transport. A symbolic pair of
    nonnegative operands below the sign bit gives the same bitwise
    result on either carrier. Larger ones require unsigned transport. -/
def binaryValue (path : String) (types : TypeEnv) (binder operand : Option Ty)
    (op : Token) (l r : Int) : Except String Int :=
  let signed := (operand.bind types.domain).any (·.lower < 0) ||
    (binder.isSome && binder == operand && (l < 0 || r < 0))
  evaluate path op l r signed

def finish (e : Expr) (value : Option Int) (checkRange := false) : Fold (Option Int) := do
  let c ← get
  let some old := c.exprs[e.site.key]? | return value
  if let some n := value then
    if checkRange || c.stored.contains e.site.key then
      if c.binder? == some old.type then
        modify fun st => {st with needs := st.needs.containing n}
      else if let some d := c.types.domain old.type then
        if n < d.lower || n > d.upper then
          liftM <| failAt c.path e.site "S_CONSTANT" s!"constant is outside domain {old.type}"
    modify fun st => {st with exprs := st.exprs.insert e.site.key {old with constant := some n}}
  return value

def literal (e : Expr) (n : Int) : Fold (Option Int) := do
  let c ← get
  let some info := c.exprs[e.site.key]? | return none
  if info.type == .named "Bool" then liftM <| failAt c.path e.site "S_TYPE" "integer is not Bool"
  let symbolic := c.binder? == some info.type
  if symbolic then modify fun st => {st with needs := st.needs.carrier n}
  let signed := (symbolic && n < 0) || (c.types.domain info.type).any (·.lower < 0)
  let lo := if signed then -(2^63 : Int) else 0
  let hi := if signed then (2^63 : Int)-1 else (2^64 : Int)-1
  if n < lo || n > hi then
    liftM <| failAt c.path e.site (if signed then "S_CONSTANT" else "S_UNSUPPORTED") "operation literal exceeds its numeric carrier"
  finish e (some n)

mutual
  def foldExpr (e : Expr) : Fold (Option Int) := do
    match e with
    | .literal _ n => literal e (Int.ofNat n)
    | .boolean _ b => finish e (some (if b then 1 else 0))
    | .name _ => return none
    | .unary op a =>
      if op.text == "-" then
        if let .literal _ magnitude := a then
          -- The negative endpoint fits in a signed word even though its unsigned
          -- magnitude cannot be a positive signed literal.
          discard <| finish a (some (Int.ofNat magnitude))
          return ← literal e (-Int.ofNat magnitude)
      if let some v ← foldExpr a then
        return ← finish e (some (if op.text == "!" then 1-v else -v)) true
      return none
    | .binary op a b =>
      let c ← get
      let x ← foldExpr a; let y ← foldExpr b
      if let (some l,some r) := (x,y) then
        let ty := c.exprs[a.site.key]?.map (·.type)
        let n ← liftM <| binaryValue c.path c.types c.binder? ty op l r
        return ← finish e (some n) true
      return none
    | .call _ args =>
      let c ← get
      let values ← args.mapM foldExpr
      if let some (.convert _) := c.exprs[e.site.key]?.bind (·.call) then
        return ← finish e (values[0]?.join) true
      return none
    | .field r _ | .propagate _ r | .awaitTask _ r => discard <| foldExpr r; return none
    | .index r _ i => discard <| foldExpr r; discard <| foldExpr i; return none
    | .window r _ lo hi => discard <| foldExpr r; discard <| foldExpr lo; discard <| foldExpr hi; return none
    | .matchValue _ value arms =>
      discard <| foldExpr value
      -- All arms retain static checks, but a dynamic selection is never folded
      -- by evaluating both branches or guessing one selected result.
      for _mem : (_,_,_,arm) in arms do discard <| foldExpr arm
      return none
    | .spawn _ body => foldBlock body; return none
  termination_by sizeOf e
  decreasing_by
    all_goals first
      | decreasing_tactic
      | (have lt := Array.sizeOf_lt_of_mem _mem; simp at lt ⊢; omega)

  def foldBlock (body : Array Stmt) : Fold Unit := do
    for _mem : stmt in body do
      match stmt with
      | .bind _ _ e | .assign _ e | .assignField _ _ e | .capture _ e | .ret _ (some e)
      | .unpack _ _ e | .usingOwner _ _ e => discard <| foldExpr e
      | .branch e yes no => discard <| foldExpr e; foldBlock yes; foldBlock no
      | .loop e xs | .count _ e xs | .patternBind _ _ e xs => discard <| foldExpr e; foldBlock xs
      | .store _ i v => discard <| foldExpr i; discard <| foldExpr v
      | .matchValue _ e arms => discard <| foldExpr e; for _arm : (_,_,xs) in arms do foldBlock xs
      | .taskScope _ xs => foldBlock xs
      | _ => pure ()
  termination_by sizeOf body
  decreasing_by
    all_goals have outer := Array.sizeOf_lt_of_mem _mem
    all_goals simp at outer <;> try omega
    all_goals have inner := Array.sizeOf_lt_of_mem _arm
    all_goals simp at inner
    all_goals omega
end

end Constants

def constants (c : Constants) (body : Array Stmt) : Except String Constants := do
  return (← Pass.finish (Constants.foldBlock body) c).2

end Vive.Surface.Elaboration
