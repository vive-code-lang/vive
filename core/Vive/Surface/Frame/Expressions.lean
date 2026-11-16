-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Parser
import Vive.Surface.Bounds
import Vive.Core.ByteLayout

namespace Vive.Surface.Frame

private def mark (s : Site) (label : String) : Compile Unit := emit s [label ++ ":"]
private def jump (s : Site) (label : String) : Compile Unit := emit s ["jump",label]

private def arithmetic (t : Token) (x y : String) : Compile String := do
  let s := t.toSite
  let out ← freshWord
  if let some cmp := comparison? t.text then
    let (op,l,r) := cmp.operands x y
    emit s ["select." ++ op,out,l,r,if cmp.reversed then "0" else "1",if cmp.reversed then "1" else "0"]
    return out
  match t.text with
  | "+" | "+%" =>
    emit s ["add",out,x,y]
    if t.text == "+" then emit s ["le",x,out,"?"]
  | "-" | "-%" =>
    if t.text == "-" then emit s ["le",y,x,"?"]
    emit s ["sub",out,x,y]
  | "*" | "*%" =>
    if t.text == "*" then
      let high ← freshWord
      emit s ["mulhi",high,x,y]
      emit s ["eq",high,"0","?"]
    emit s ["mul",out,x,y]
  | "/" | "%" =>
    let other ← freshWord
    let (q,r) := if t.text == "/" then (out,other) else (other,out)
    emit s ["divmod",q,r,x,y,"?"]
  | "<<" | ">>" =>
    if let some count := y.toNat? then
      if count >= 64 then emit s ["le",y,"63","?"]
    else emit s ["le",y,"63","?"]
    if t.text == "<<" then
      let limit ← freshWord
      emit s ["shr",limit,toString wordMax,y]
      emit s ["le",x,limit,"?"]
    emit s [if t.text == "<<" then "shl" else "shr",out,x,y]
  | "&" => emit s ["and",out,x,y]
  | "^" => emit s ["xor",out,x,y]
  | "|" => emit s ["or",out,x,y]
  | _ => problem t "unknown word operator"
  return out

private def viewRoot (t : Token) : Compile (String × Bool) := do
  let n ← resolve t.text
  match ← placeType n with
  | some "span" => return (n,true)
  | some "bytes" | some "mutbytes" => return (n,false)
  | _ => problem t "expected a byte or word view"

mutual
  private partial def word (e : Expr) : Compile String := do
    match e with
    | .literal s n =>
      if n > wordMax then problem (s.token "") "integer does not fit in a word"
      return toString n
    | .boolean _ b => return if b then "1" else "0"
    | .name t => resolve t.text
    | .unary op arg =>
      let x ← word arg
      match op.text with
      | "!" =>
        let r ← freshWord
        emit op.toSite ["select.eq",r,x,"0","1","0"]
        return r
      | "-" => return ← arithmetic op "0" x
      | _ => problem op "unknown unary word operator"
    | .binary op lhs rhs =>
      if op.text == "&&" || op.text == "||" then
        let r ← freshWord
        let yes ← freshLabel
        let no ← freshLabel
        let done_ ← freshLabel
        branch e yes no
        mark op.toSite yes; emit op.toSite ["set",r,"1"]; jump op.toSite done_
        mark op.toSite no; emit op.toSite ["set",r,"0"]; mark op.toSite done_
        return r
      arithmetic op (← word lhs) (← word rhs)
    | .field (.name t) field =>
      unless field.text == "len" do problem field "expected a view length"
      let (root,span) ← viewRoot t
      let r ← freshWord
      emit field.toSite [if span then "span.len" else "bytes.len",r,root]
      return r
    | .index base s idx =>
      let (root,op,layout) ← match base with
        | .name t => do
          let (root,span) ← viewRoot t
          pure (root,if span then "span.load" else "bytes.load",[])
        | .field (.name t) format => do
          let (root,span) ← viewRoot t
          if span then problem format "packed layouts require a byte view"
          let .ok _ := Core.ByteLayout.parse format.text | problem format "unknown byte layout"
          pure (root,"bytes.read",[format.text])
        | _ => problem (s.token "[") "expected a named view"
      let i ← word idx
      let r ← freshWord
      emit s ([op,r,root,i] ++ layout ++ ["?"])
      return r
    | .call t args =>
      if t.text == "Word" then
        let #[a] := args | problem t "Word expects one operand"
        return ← word a
      let mut inputs := #[]
      for a in args do
        let x ← word a
        if let some ty ← placeType x then
          if ["bytes","mutbytes","span"].contains ty then
            inputs := inputs.push x
            continue
          if !ty.isEmpty && ty != "word" then problem t "pass non-word places with an explicit call"
        let snapshot ← freshWord
        emit a.site ["set",snapshot,x]
        inputs := inputs.push snapshot
      let out ← freshWord
      let r ← freshWord
      emit t.toSite (["call",t.text] ++ inputs.toList ++ [out,"?"])
      emit t.toSite ["set",r,out]
      -- A fresh result position must be vacant again on the next loop iteration.
      emit t.toSite ["clear",out]
      return r
    | _ => problem (e.site.token "") "expected a word expression or an explicit place operation"

  private partial def branch (e : Expr) (yes no : String) : Compile Unit := do
    match e with
    | .unary t arg =>
      if t.text == "!" then return ← branch arg no yes
    | .binary t lhs rhs =>
      if t.text == "&&" || t.text == "||" then
        let right ← freshLabel
        if t.text == "&&" then branch lhs right no else branch lhs yes right
        mark t.toSite right
        return ← branch rhs yes no
      if let some cmp := comparison? t.text then
        let (op,x,y) := cmp.operands (← word lhs) (← word rhs)
        emit t.toSite [op,x,y,"->",if cmp.reversed then no else yes,if cmp.reversed then yes else no]
        return
    | _ => pure ()
    let x ← word e
    emit e.site ["eq",x,"0","->",no,yes]
end

def operand : Compile String := do word (← syntaxP Vive.Surface.expression)

def expressionInto (dest : String) : Compile Unit := do
  let e ← syntaxP Vive.Surface.expression
  let x ← word e
  emit e.site ["set",dest,x]

/-- Indexed writes use the same bounds/refusal edge as reads. Core owns
    mutability and carrier checking for the selected byte layout. -/
def store : Compile Unit := do
  let t ← name
  let root ← resolve t.text
  let layout ← if ← accept "." then do
    let fmt ← name
    let .ok _ := Core.ByteLayout.parse fmt.text | problem fmt "unknown byte layout"
    pure (some fmt.text)
  else pure none
  expect "["
  let idx ← operand
  expect "]"; expect "="
  let v ← operand
  expect ";"
  match layout with
  | some fmt => emit t.toSite ["bytes.write",root,idx,fmt,v,"?"]
  | none => emit t.toSite ["bytes.store",root,idx,v,"?"]

def condition (yes no : String) : Compile Unit := do
  branch (← syntaxP Vive.Surface.expression) yes no

private def fallsThrough : Compile Bool := do
  let some line := (← get).lines.back? | return true
  return match line.words.head? with
    | some "return" | some "jump" | some "fault" | some "tail" => false
    | _ => true

/-- Parse a structured control statement. The supplied block reader owns lexical
    scope and can mix place operations and nested word control. -/
partial def structured? (block : Compile Unit) : Compile Bool := do
  let tok ← peek
  let s := tok.toSite
  match tok.text with
  | "if" =>
    discard take
    let yes ← freshLabel
    let no ← freshLabel
    condition yes no
    mark s yes; block
    if ← accept "else" then
      let fall ← fallsThrough
      let done_ ← freshLabel
      if fall then jump s done_
      mark s no
      if (← peek).text == "if" then discard <| structured? block else block
      if fall then mark s done_
    else mark s no
  | "while" =>
    discard take
    let test ← freshLabel
    let body ← freshLabel
    let stop ← freshLabel
    mark s test; condition body stop; mark s body
    let outer := (← get).loopTargets
    modify fun state => {state with loopTargets := (stop,test)::outer}
    block
    modify fun state => {state with loopTargets := outer}
    if ← fallsThrough then jump s test
    mark s stop
  | "for" =>
    discard take
    let index ← name
    expect "in"; expect "0"; expect ".."
    let upper ← freshWord
    expressionInto upper
    withScope do
      let visible ← declare index "word"
      let i ← freshWord
      let test ← freshLabel
      let body ← freshLabel
      let advance ← freshLabel
      let stop ← freshLabel
      emit s ["set",i,"0"]
      mark s test; emit s ["lt",i,upper,"->",body,stop]
      mark s body; emit s ["set",visible,i]
      let outer := (← get).loopTargets
      modify fun state => {state with loopTargets := (stop,advance)::outer}
      block
      modify fun state => {state with loopTargets := outer}
      mark s advance; emit s ["add",i,i,"1"]; jump s test
      mark s stop
  | "break" | "continue" =>
    discard take
    let (stop,test)::_ := (← get).loopTargets | problem tok "loop transfer outside a loop"
    expect ";"
    jump s (if tok.text == "break" then stop else test)
  | _ => return false
  return true

end Vive.Surface.Frame
