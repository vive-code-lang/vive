-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Headers
import Vive.Surface.Intrinsic
import Vive.Surface.Syntax

namespace Vive.Surface.Parser
open scoped Pass.Recursion

@[inline] def nextDepth (l r text : String) (depth : Nat) : Nat :=
  let d := if text == l then depth+1 else depth
  if text == r then d-1 else d

/-- Scan the balanced extent without advancing the declaration reader.
The first closing token at depth one delimits the original source slice. -/
def closeAt (l r : String) (ts : Array Token) (i depth : Nat) : Parse Nat :=
  if h : i < ts.size then
    let t := ts[i]
    let next := nextDepth l r t.text depth
    if t.text == r && next == 0 then pure (i+1)
    else if t.text == "<eof>" then syntaxError t s!"expected {r}, found <eof>"
    else closeAt l r ts (i+1) next
  else do syntaxError (← peek) s!"expected {r}"
termination_by ts.size - i

def balancedEnd (l r : String) : Parse Nat := do
  let c ← get
  closeAt l r c.tokens c.pos 0

def skipBalanced (l r : String) : Parse Unit := do
  unless (← peek).text == l do syntaxError (← peek) s!"expected {l}, found {(← peek).text}"
  let pos ← balancedEnd l r
  modify fun c => {c with pos}

def continuations : Parse Unit := do
  unless (← peek).text == "else" do skipBalanced "{" "}"
  if ← accept "else" then skipBalanced "{" "}"

def operationTail (start : Nat) : Parse FunctionDecl := do
  continuations
  -- The operation parser reports its first invalid token, including a trailing semicolon.
  discard <| accept ";"
  let c ← get
  return {body := .operation (c.tokens.extract start c.pos)}

def forwardingTarget : Parse Token := do
  let qualifier ← identifier
  unless ← accept "." do
    parseError qualifier "S_FORWARD" "forwarding requires a direct imported public function"
  let member ← identifier
  return {qualifier with text := qualifier.text ++ "." ++ member.text}

def scalarExpr : Expr → Bool
  | .literal .. | .boolean .. => true
  | _ => false

def readBinding (seen : Std.HashSet String) : Parse (Token × Expr) := do
  let formal ← identifier
  if seen.contains formal.text then duplicate formal "duplicate forwarding binding"
  expect ":"
  let t ← peek
  if t.text == "-" then parseError t "S_FORWARD" "forwarding bindings require unsigned scalar literals"
  let v ← expression
  unless scalarExpr v do parseError t "S_FORWARD" "forwarding bindings require scalar literals"
  return (formal,v)

def forwardedBindings : Parse (Array (Token × Expr)) := do
  expect "("
  if ← accept ")" then return #[]
  let mut xs := #[]
  let mut names : Std.HashSet String := {}
  repeat
    let x ← readBinding names
    names := names.insert x.1.text
    xs := xs.push x
    unless ← accept "," do break
  expect ")"
  return xs

def forwarded (start : Nat) : Parse FunctionDecl := do
  let target ← forwardingTarget
  let c ← get
  let close ← balancedEnd "(" ")"
  if ["{","else"].contains (c.tokens[close]?.map (·.text) |>.getD "") then
    skipBalanced "(" ")"
    return ← operationTail start
  let bindings ← forwardedBindings
  expect ";"
  return {body := .forwarding target bindings}

def typeParameters (role : ModuleRole) : Parse (Array Token) := do
  unless ← accept "[" do return #[]
  let at_ ← peek
  unless role != .interface do
    parseError at_ "S_UNSUPPORTED" "numeric template headers require a Source definition"
  let binder ← identifier
  unless ← accept "]" do
    parseError (← peek) "S_UNSUPPORTED" "numeric template headers require exactly one type parameter"
  return #[binder]

def opensBody (t : Token) := t.text == "{" || t.text == "=>"

def resultContract (isPublic : Bool) (role : ModuleRole) (binders : Array Token) (params : Array ParamDecl) :
    Parse (Option TypeRef) := do
  if ← accept "->" then return some (← typeRef)
  let start ← peek
  unless !isPublic && role != .interface && binders.isEmpty && opensBody start do
    parseError start "S_UNSUPPORTED" "an explicit return contract is required"
  if let some p := params.find? (!·.permitsInferredReturn) then
    parseError p.name "S_UNSUPPORTED" s!"write the type of {p.name.text} for {p.mode.spelling} access"
  return none

def checkTemplate (binders : Array Token) (params : Array ParamDecl) (result : Option TypeRef) : Parse Unit := do
  let some binder := binders[0]? | return
  if let some p := params.find? (fun p => p.mode != .value || p.type.isNone) then
    parseError p.name "S_UNSUPPORTED" "numeric template parameters require explicit contracts and value access"
  unless (match result with
    | some (.named ty) => ty.text == binder.text || Intrinsic.boolean ty.text
    | _ => false) do
    parseError binder "S_UNSUPPORTED" "numeric template result must be its type parameter or intrinsic Bool"
  unless opensBody (← peek) do
    parseError (← peek) "S_UNSUPPORTED" "numeric template headers require an ordinary body without effects or provider binding"

def signature (isPublic : Bool) (role : ModuleRole) (binders : Array Token) : Parse FunctionDecl := do
  let params ← parseParams isPublic
  let result ← resultContract isPublic role binders params
  checkTemplate binders params result
  let effectStart ← peek
  let effects ← parseEffects
  let exits ← if role == .interface then parseExits else pure #[]
  if role != .interface && effects.isSome && ["=",";"].contains (← peek).text then
    parseError effectStart "S_EFFECT" "effect annotations require an ordinary function body"
  return {typeParameters := binders,params,result,effects,exits}

def providerArgs : Parse (Array Token) := do
  unless ← accept "[" do return #[]
  let args ← commaList identifier
  expect "]"
  return args

/-- Both body forms retain their authored endpoints for diagnostics and edits. -/
def valueBody : Parse (Array Stmt) := do
  let head ← peek
  unless head.text == "=>" do return ← block
  discard take
  let stmt ← returned head expression
  return #[← locatedStatement head stmt]

def definition (f : FunctionDecl) : Parse FunctionDecl := do
  if ← accept "=" then
    let target ← identifier
    let args ← providerArgs
    expect ";"
    return {f with body := .provider target args}
  if ← accept ";" then return f
  let opening ← peek
  let statements ← valueBody
  let c ← get
  return {f with body := .statements statements,bodySpan := some (opening,c.tokens[c.pos-1]!)}

def lexicalOperation (binders : Array Token) : Parse Bool := do
  unless binders.isEmpty && (← peek).text == "(" do return false
  let c ← get
  let close ← balancedEnd "(" ")"
  return c.tokens[close]?.any (·.text == "=")

def lexicalTail (start : Nat) : Parse FunctionDecl := do
  skipBalanced "(" ")"; expect "="; discard reference; skipBalanced "(" ")"
  operationTail start

def functionDecl (isPublic : Bool) (start : Nat) (role : ModuleRole) : Parse FunctionDecl := do
  if ← accept "=" then return ← forwarded start
  let binders ← typeParameters role
  if ← lexicalOperation binders then return ← lexicalTail start
  let f ← signature isPublic role binders
  definition f

end Vive.Surface.Parser
