-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Storage.ExpressionType
import Vive.C.Storage.Syntax

/-! A stored value is read when its expression undergoes lvalue
conversion. A pointer used as the base of a subscript selects a
location by its element stride. Assignments, increments and library
calls change the store within the enclosing full expression. -/
namespace Vive.C.Storage

private def unary : Scalar.Unary → Value → Option Value
  | .logicalNot,v => do return .bool !(← v.truth)
  | op,.number x => (Scalar.unary op x).map Value.number
  | _,_ => none

def binary (ts : Types) (op : Scalar.Binary) (x y : Value) : Option Value :=
  match op,x,y with
  | .add,.pointer l,.number n | .add,.number n,.pointer l => (l.index ts n.val).map Value.pointer
  | .sub,.pointer l,.number n => (l.index ts (-n.val)).map Value.pointer
  | .eq,.pointer l,.pointer r | .ne,.pointer l,.pointer r => do
    let same := l.addr.base == r.addr.base && l.addr.pos == r.addr.pos
    return .bool (if op == .eq then same else !same)
  | _,.number a,.number b => (Scalar.binary op a b).map Value.number
  | _,_,_ => none

def bump (ctx : Context α) (l : Location) (inc post : Bool) : Code α Value := do
  let prev ← ctx.read l
  let v ← liftM (binary ctx.types (if inc then .add else .sub) prev (.number ⟨.int,1⟩))
  let next ← liftM (v.convert ctx.types l.ty)
  ctx.write l next true
  return if post then prev else next

private def member (ts : Types) (src : Result) (field : String) : Option Result :=
  match src with
  | .lvalue l => (l.member ts field).map Result.lvalue
  | .rvalue v => (v.field ts field).map Result.rvalue

mutual
  def evaluate (ctx : Context α) : Term → Code α Result
    | .literal n => pure (.rvalue (.number n))
    | .null => pure (.rvalue .null)
    | .name id => do liftM (ctx.variable_ (← get).1 id)
    | .field src id => do liftM (member ctx.types (← evaluate ctx src) id)
    | .index base i => do
      let (ptr,n) ← unsequenced (ctx.val (evaluate ctx base)) (ctx.val (evaluate ctx i))
      let p ← liftM ptr.asPointer
      let k ← liftM n.asNumber
      return .lvalue (← liftM (p.index ctx.types k.val))
    | .deref p => do
      let x ← ctx.val (evaluate ctx p)
      return .lvalue (← liftM x.asPointer)
    | .address src => do return .rvalue (.pointer (← Code.place (evaluate ctx src)))
    | .unary op src => do
      let val ← ctx.val (evaluate ctx src)
      return .rvalue (← liftM (unary op val))
    | .binary op x y => do
      let (a,b) ← unsequenced (ctx.val (evaluate ctx x)) (ctx.val (evaluate ctx y))
      return .rvalue (← liftM (binary ctx.types op a b))
    | .logical and_ x y => do
      let v ← ctx.val (evaluate ctx x)
      let b ← liftM v.truth
      if b != and_ then return .rvalue (.bool b)
      let z ← ctx.val (evaluate ctx y)
      return .rvalue (.bool (← liftM z.truth))
    | .then_ x y => do
      let _ ← ctx.val (evaluate ctx x)
      return .rvalue (← ctx.val (evaluate ctx y))
    | .assign dst value => do
      let (l,v) ← unsequenced (Code.place (evaluate ctx dst)) (ctx.val (evaluate ctx value))
      let r ← liftM (v.convert ctx.types l.ty)
      ctx.write l r true
      return .rvalue r
    | .conditional test yes no => do
      let ty ← liftM (typeOf ctx (← get).1 (.conditional test yes no))
      let take ← liftM (← ctx.val (evaluate ctx test)).truth
      let result ← if take then ctx.val (evaluate ctx yes) else ctx.val (evaluate ctx no)
      return .rvalue (← liftM (result.convert ctx.types ty))
    | .cast ty src => do
      let val ← ctx.val (evaluate ctx src)
      if ty == .void then return .rvalue (.object "void" #[])
      return .rvalue (← liftM (val.convert ctx.types ty true))
    | .measure x => do
      let ty ← liftM (typeOf ctx (← get).1 x)
      return .rvalue (.nat (← liftM (ctx.types.size ty)))
    | .offset t path => do return .rvalue (.nat (← liftM (ctx.types.offset t path)))
    | .size ty => do return .rvalue (.nat (← liftM (ctx.types.size ty)))
    | .bump x inc post => do
      let l ← Code.place (evaluate ctx x)
      return .rvalue (← bump ctx l inc post)
    | .invoke name args => do return .rvalue (← ctx.call name args (← arguments ctx args))
    | .initializer ty [] .nil => do return .rvalue (← liftM (Value.zero ctx.types ty))
    | .initializer ty names data => do
      let fields ← liftM (ctx.types.fields (.named ty))
      guard (names.length == fields.length && (names.zip fields).all (fun (id,f) => id.all (· == f.name)))
      let xs ← arguments ctx data
      return .rvalue (← liftM (Value.record ctx.types ty xs))

  def arguments (ctx : Context α) : Arguments → Code α (List Value)
    | .nil => pure []
    | .cons head tail => do
      let (x,xs) ← unsequenced (ctx.val (evaluate ctx head)) (arguments ctx tail)
      return x::xs
end

def Action.run (ctx : Context α) : Action → Code α (Option String)
  | .discard x => do
    let _ ← ctx.val (evaluate ctx x)
    return none
  | .assign dst src => do
    let (l,r) ← unsequenced (Code.place (evaluate ctx dst)) (ctx.val (evaluate ctx src))
    ctx.write l r true
    return none
  | .modify op dst src => do
    let old := do
      let l ← Code.place (evaluate ctx dst)
      return (l,← ctx.read l)
    let ((l,x),y) ← unsequenced old (ctx.val (evaluate ctx src))
    ctx.write l (← liftM (binary ctx.types op x y)) true
    return none
  | .branch expr label => do
    let cond ← ctx.val (evaluate ctx expr)
    return if ← liftM cond.truth then some label else none

def steps (ctx : Context α) (fallback : Destination) (w : α) : List Action → Option (Destination × α)
  | [] => some (fallback,w)
  | x::rest => do
    let (label,w) ← (x.run ctx).runOne w
    if let some y := label then return (.label y,w)
    steps ctx fallback w rest

def Block.run (ctx : Context α) (b : Block) (s : α) := steps ctx b.next s b.actions

end Vive.C.Storage
