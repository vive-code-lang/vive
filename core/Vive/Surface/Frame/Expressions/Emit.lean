-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Views
import Vive.Surface.Frame.Parser

/-! Lowering primitives for branches, typed result slots and scalar conversions. -/

namespace Vive.Surface.Frame.Expressions

def mark (s : Site) (label : String) : Compile Unit := emit s [label ++ ":"]
def jump (s : Site) (label : String) : Compile Unit := emit s ["jump",label]

def choose (s : Site) (test : String → String → Compile Unit)
    (onTrue onFalse : Compile String) : Compile Unit := do
  let yes ← freshLabel
  let no ← freshLabel
  let done_ ← freshLabel
  test yes no
  mark s yes
  discard onTrue
  jump s done_
  mark s no
  discard onFalse
  mark s done_

def resultPlace (dest : Option String) : Compile String :=
  match dest with
  | some name => pure name
  | none => freshWord

def floatType? (place : String) : Compile (Option String) := do
  let some ty ← placeType place | return none
  return ← floatName? ty

def integerType? (place : String) : Compile (Option String) := do
  let some ty ← placeType place | return none
  return if ← isFixedInteger ty then some ty else none

/-- Name the whole type if selected, otherwise name its constructors in scope. -/
def visibleType (types : TypeNames) (ty : String) : String :=
  let names : TypeNames := {bindings := Source.preferredNames types.bindings}
  (names.getD ty (names.resolve ty)).replace Core.TypeExpr.nominalPrefix ""

/-- A tuple, nested call or shadowed local can receive a value in
    generated storage. Name the destination only if it occurs in source. -/
def conversionError (t : Token) (dst ty source : String) (arg := "value") : Compile α := do
  let ctx ← get
  let target := visibleType ctx.calls.nominals ty
  let expected := if ctx.calls.parameters.contains ty then s!"type parameter {target}" else target
  let named := dst != anonymousResult && !privateName dst && ctx.reserved.contains dst
  let place := if named then s!"'{dst}'" else "The result"
  let hint := if ctx.shapes.boolean ty then s!"Use a comparison such as {arg} != 0."
    else if (Core.TypeExpr.nominalName? ty).isSome then s!"Rename the type parameter before converting to {target}."
    else s!"Use {target}({arg}) to check the conversion."
  syntaxP <| parseError t "S_TYPE" s!"{place} expects {expected}. {source}. {hint}"

def floatResult (site : Site) (ty : String) (dest : Option String)
    (operation : String) (args : List String) : Compile String := do
  let out ← match dest with | some dst => pure dst | none => freshSlot ty
  emit site (operation :: out :: args)
  return out

def isBoolean (dest : Option String) : Compile Bool := do
  return (← dest.mapM placeType).join.any (← get).shapes.boolean

def assignSlot (s : Site) (dest : Option String) (value : String) : Compile String := do
  let some out := dest | return value
  let source ← placeType value
  -- `dup` can copy through a shared reference. `int.set` takes an
  -- integer slot or a literal in the destination's domain.
  let target := (← placeType out).getD "word"
  if (← isFixedInteger target) && !source.any (← get).calls.reborrows then
    emit s ["int.set",out,value]
    return out
  let ty := source.getD "word"
  if ((← get).calls.wholeRead? ty target).isSome then
    emit s ["borrow.place",out,value]
    return out
  let shapes := (← get).shapes
  let op := if shapes.boolean ty && !shapes.boolean target then "bool-word" else if ty != "word" then "dup" else "set"
  emit s [op,out,value]
  return out

def assignBoolean (s : Site) (dest : Option String) (v : Bool) : Compile String := do
  if ← isBoolean dest then
    emit s ["bool-set",dest.get!,toString v]
    return dest.get!
  assignSlot s dest (if v then "1" else "0")

def publishResult (site : Site) (dst src : String) : Compile Unit := do
  if dst == src then return
  let ty ← placeType src
  let shapes := (← get).shapes
  if ty.any shapes.isWord || (ty.any shapes.boolean && (← placeType dst).any shapes.isWord) then
    discard <| assignSlot site (some dst) src
  else emit site ["move",src,dst]

def resultSlot (site : Site) (ty : String) (scratch := false) : Compile String := do
  let slot ← freshSlot ty
  beginResult site slot ty scratch
  return slot

/-- Each operator calls a concrete private leaf in the current file.
    A fresh output permits either operand to be the assignment destination. -/
def ambient (site : Site) (ty op : String) (args : List String) (output : String)
    (dest : Option String := none) : Compile String := do
  unless ty == "f32" || ty == "f64" do
    problem (site.token op) "ambient operators require concrete f32 or f64 operands"
  let worker ← internWorker .ambient (ty ++ "_" ++ op) fun name st => do
    let header := ["private","ambient","fn",name.stem,"=",ty ++ "." ++ op]
    return {header := ⟨site.line,.text header,st.file,site.column⟩}
  let result ← resultSlot site output
  emit site (["call",worker.stem] ++ args ++ [result,"?"])
  let some dst := dest | return result
  publishResult site dst result
  return dst

def openWholeView (site : Site) (src ty op lengthOp : String) : Compile String := do
  let n ← freshWord
  let dst ← freshSlot ty
  emit site [lengthOp,n,src]
  emit site [op,dst,src,"0",n,"?"]
  return dst

def readInteger (site : Site) (dst src : String) (r : IntegerRead) : Compile Unit := do
  if r.fit matches .identity then
    discard <| assignSlot site (some dst) src
    return
  let value ← r.referent?.elim (pure src) fun ty => do
    let cell ← freshSlot ty
    emit site ["dup",cell,src]
    return cell
  numericChecks site (r.fit matches .checked) (integerInto site r.fit.promotion? dst value)

def castInto (site : Site) (dst src : String) : Compile Unit := do
  let s ← get
  readInteger site dst src (s.shapes.integerRead s.calls.storageType? (← placeType src) (← placeType dst) true)

/-- A typed operation owns its arithmetic domain. Publish a total
    promotion only once the operation has produced a value. -/
def scalarResult (s : Site) (ty : String) (dest expected : Option String)
    (write : String → Compile Unit) : Compile String := do
  let target := ((← dest.mapM placeType).join <|> expected).getD ty
  let fit := (← get).shapes.integerFit (some ty) (some target)
  if let .wider d := fit then
    let out ← dest.elim (freshSlot target) pure
    let src ← freshSlot ty
    write src
    integerInto s (some d) out src
    return out
  let out ← (if fit matches .identity then dest else none).elim (freshSlot ty) pure
  write out
  if dest == some out then return out
  assignSlot s dest out

end Vive.Surface.Frame.Expressions
