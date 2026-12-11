-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.Call
import Vive.Compiler.Correspondence.Marked.Body.Arithmetic

namespace Vive.Compiler.Correspondence.Marked.Body

def truth (d : Datum) : Action Bool := do
  test ⟨.eq, ← word d, .literal 1⟩

def boolean (b : Bool) := Datum.atom (.literal (if b then 1 else 0))

private def bits : String → Option Core.IR.Bin
  | "&" => some .band
  | "|" => some .bor
  | "^" => some .xor
  | _ => none

private def compareText (x y : Atom) : Action Bool :=
  ⟨fun s k => .call .textEq [⟨0,x⟩,⟨1,y⟩] fun b => k b {s with index := s.index+1}⟩

private def binary (c : Expression.Source) (site left : Surface.Site) (op : String) (a b : Datum) : Action Datum := do
  let x ← word a
  let y ← word b
  if let some kind := operation op then return ← number c site kind x y
  if ["/","%","<<",">>"].contains op then
    let some info := c.fn.exprs[site.key]? | missing "missing division or shift result type"
    let bounds ← readResult (domain c.types info.type)
    if bounds.signed then missing "requires unsigned division or shift"
    let result ← if op == "/" || op == "%" then divided site (op == "%") x y else shifted site (op == "<<") x y
    checked site bounds result
    return .atom result
  if let some kind := bits op then
    let some info := c.fn.exprs[site.key]? | missing "missing bitwise result type"
    let result := Atom.apply kind x y
    checked site (← readResult (domain c.types info.type)) result
    return .atom result
  let some info := c.fn.exprs[left.key]? | missing "missing comparison operand type"
  if info.type == .text then
    let same ← compareText x y
    if op == "==" then return boolean same
    if op == "!=" then return boolean (!same)
    missing s!"unsupported text operator '{op}'"
  let bounds ← readResult (domain c.types info.type)
  let orderedX := bounds.operand x
  let orderedY := bounds.operand y
  let value ← match op with
    | "==" => test ⟨.eq, x, y⟩
    | "!=" => not <$> test ⟨.eq, x, y⟩
    | "<" => test ⟨.lt, orderedX, orderedY⟩
    | "<=" => test ⟨.le, orderedX, orderedY⟩
    | ">" => test ⟨.lt, orderedY, orderedX⟩
    | ">=" => test ⟨.le, orderedY, orderedX⟩
    | _ => missing s!"unsupported operator '{op}'"
  return boolean value

private def bindFields (names : Array Surface.Token) (fields : List Datum) : Action Unit := do
  for (n, data) in names.toList.zip fields do
    if n.text != "_" then bindName n data

def pattern (c : Expression.Source) (tag : Surface.Token) (names : Array Surface.Token)
    (v : Datum) : Action Bool := do
  if let .owner key := v then return ← matchOwner c tag.tagName names key
  let (label, fields) ← arm c.types v
  if tag.tagName != label then return false
  bindFields names fields
  return true

/-- A refutable binding compares its one named constructor with the
active tag. All other tags take its authored failure continuation. -/
def refutable (c : Expression.Source) (tag : Surface.Token) (names : Array Surface.Token) (v : Datum) : Action Bool := do
  if let .owner key := v then return ← refutableOwner c tag names key
  let .packed ty (value :: fields) := v | return ← pattern c tag names v
  let cases_ := c.types.alternatives ty
  let some pos := cases_.findIdx? (·.1 == tag.tagName) | missing s!"unknown constructor '{tag.text}'"
  unless ← test ⟨.eq,value,.literal pos.toUInt64⟩ do return false
  bindFields names (← unpack c.types cases_[pos]!.2.toList fields)
  return true

/-- Evaluate subexpressions and actuals from left to right. Propagation
observes the pending duties left by the operand's calls. -/
def eval (c : Expression.Source) (expr : Surface.Expr) : Action Datum := do
  match expr with
  | .literal _ w => return .atom (.literal w.toUInt64)
  | .unary op v =>
    if op.text == "!" then return .atom (.apply .xor (← word (← eval c v)) (.literal 1))
    if op.text == "~" then
      return ← binary c op.toSite v.site "^" (← eval c v) (.atom (.literal (-1)))
    if let .literal _ w := v then
      if op.text == "-" then return .atom (.literal (0 - w.toUInt64))
    missing s!"unsupported unary '{op.text}'"
  | .boolean _ v => return boolean v
  | .name tok => lookup tok.text
  | .window parent site first stop =>
    let p ← word (← eval c parent)
    let lo ← word (← eval c first)
    let hi ← word (← eval c stop)
    unless ← test ⟨.le, lo, hi⟩ do leave site .guard .trap
    unless ← test ⟨.le, hi, .length p⟩ do leave site .guard .trap
    return .window site (.window p lo (.apply .sub hi lo))
  | .field root t =>
    let parent ← eval c root
    let ty := (c.fn.exprs[root.site.key]?).map (·.type)
    if t.text == "len" && ty.any (fun ty => ty matches .hostSlice _ | .view _ | .text) then
      return .atom (.length (← word parent))
    if let some (Surface.Ty.host name) := ty then
      let some fields := c.types.hosts[name]? | missing s!"missing host record '{name}'"
      let some pos := fields.ordered.findIdx? (·.1 == t.text) | missing s!"missing host field '{t.text}'"
      return .atom (.field (.deref (← word parent)) pos)
    member c.types t parent
  | .index parent site pos =>
    let some (Surface.Ty.hostSlice _) := (c.fn.exprs[parent.site.key]?).map (·.type) | missing "requires a host slice"
    let slice_ ← word (← eval c parent)
    let index ← word (← eval c pos)
    if let some info := c.fn.exprs[pos.site.key]? then
      if let .ok bounds := domain c.types info.type then checked pos.site bounds index
    let item := Atom.element slice_ index
    unless ← test (Test.present item) do leave site .guard .trap
    return .atom item
  | .binary op lhs rhs =>
    let x ← eval c lhs
    if op.text == "&&" then
      if ← truth x then return ← eval c rhs else return boolean false
    if op.text == "||" then
      if ← truth x then return boolean true else return ← eval c rhs
    binary c op.toSite lhs.site op.text x (← eval c rhs)
  | .propagate tok arg => active c tok.toSite .propagation (← eval c arg)
  | .call name args =>
    let values ← args.toList.attach.mapM fun arg => eval c arg.val
    call c name.toSite values
  | .matchValue tok e arms =>
    let value ← eval c e
    let selected ← inScope do
      for arm in arms.toList.attach do
        if ← pattern c arm.val.1 arm.val.2.1 value then
          return ← eval c arm.val.2.2.2
      missing "missing Result arm"
    let some ty := c.fn.exprs[tok.toSite.key]? | missing "missing match type"
    inspect c.types tok.toSite ty.type selected
    return selected
  | _ => missing s!"unsupported expression on line {expr.site.line}"
termination_by sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals try omega
  · have sm := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp arg.property)
    omega
  · obtain ⟨⟨x, y, z, body⟩, mem⟩ := arm
    have sm := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp mem)
    simp at sm ⊢
    omega

/-- A boolean consumed by control flow selects an edge directly. -/
def condition (c : Expression.Source) (expr : Surface.Expr) : Action Bool := do
  if let .unary op v := expr then
    if op.text == "!" then return !(← condition c v)
  if let .binary op lhs rhs := expr then
    if op.text == "&&" then
      if ← condition c lhs then return ← condition c rhs else return false
    if op.text == "||" then
      if ← condition c lhs then return true else return ← condition c rhs
  truth (← eval c expr)

end Vive.Compiler.Correspondence.Marked.Body
