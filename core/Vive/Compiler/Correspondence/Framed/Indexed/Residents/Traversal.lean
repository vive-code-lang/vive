-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Loan
import Vive.Compiler.Correspondence.Framed.Indexed.Operations.Code

/-! Successive loans alternate a resident subscript with its
    optional declared member. The final member is copied directly. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Residents
open Core

structure Cell (p : Frame.Order.Program) (q : CheckedProc) (x : Index) (stop src dst : Nat) : Prop
    extends Held p q x.value.ready stop dst src (.cell x.value.value) where
  read : Operations.Enabled p q x.value.ready (.borrowCell dst src x.value.value)

private def holdCell (p : Frame.Order.Program) (q : CheckedProc) (sites : Sites p q) (x : Index) (stop src dst : Nat) :
    Result (PLift (Cell p q x stop src dst)) := do
  let kept ← hold p q sites x.value.ready stop dst src (.cell x.value.value)
  let use ← Operations.check p q sites x.value.ready (.borrowCell dst src x.value.value)
  return ⟨kept.down,use.down⟩

inductive Step (p : Frame.Order.Program) (q : CheckedProc) (x : Index) (stop src : Nat) (row : Ty) : Nat → Ty → Prop
  | whole (empty : x.fields = []) (loan : Cell p q x stop src dst) : Step p q x stop src row dst row
  | part (layout : Layout p q row x.fields path ty) (cell : Cell p q x mid src loan)
      (field : Held p q mid stop dst loan (.member path)) : Step p q x stop src row dst ty

structure Member where
  slot : Nat
  ty : Ty

private def loanAt (p : Frame.Order.Program) (x : Index) : Result (Nat × Nat) :=
  match p.read x.value.ready with
  | some (.step (.borrowCell slot ..) y _) => .ok (slot,y)
  | _ => .error s!"missing resident loan at {x.value.ready}"

private def next (p : Frame.Order.Program) (q : CheckedProc) (sites : Sites p q)
    (x : Index) (stop src : Nat) (row : Ty) : Result {m : Member // Step p q x stop src row m.slot m.ty} := do
  let (loan,mid) ← loanAt p x
  if whole : x.fields = [] then
    let cell ← holdCell p q sites x stop src loan
    return ⟨⟨loan,row⟩,.whole whole cell.down⟩
  let some (.step (.borrow dst ..) ..) := p.read mid | throw s!"missing resident member at {mid}"
  match h : FieldProjection.resolve p.graph.records q.decl.layoutSite (.ref row) x.fields with
  | .error e => throw e
  | .ok (path,ty) =>
    let cell ← holdCell p q sites x mid src loan
    let field ← hold p q sites mid stop dst loan (.member path)
    return ⟨⟨dst,ty⟩,.part h cell.down field.down⟩

structure Copy where
  src : Nat
  path : Core.PlacePath

def Copy.op (c : Copy) (dst : Nat) : Op := .scalar dst (.project c.src c.path)

inductive Route (p : Frame.Order.Program) (q : CheckedProc) (stop : Nat) (leaf : Ty) (copy : Copy) :
    Ty → Nat → Index → List Index → Prop
  | last (ty : element parent = some row) (cell : Cell p q x stop src copy.src)
      (field : Layout p q row x.fields copy.path leaf) : Route p q stop leaf copy parent src x []
  | more (ty : element parent = some row) (step : Step p q x y.value.ready src row dst child)
      (rest : Route p q stop leaf copy child dst y ys) : Route p q stop leaf copy parent src x (y::ys)

def traverse (p : Frame.Order.Program) (q : CheckedProc) (sites : Sites p q) (stop : Nat) (leaf ty : Ty)
    (src : Nat) (x : Index) (rest : List Index) : Result {c : Copy // Route p q stop leaf c ty src x rest} :=
  match carrier : element ty with
  | none => .error s!"missing resident type at {x.value.ready}"
  | some row =>
    match rest with
    | [] =>
      match h : FieldProjection.resolve p.graph.records q.decl.layoutSite (.ref row) x.fields with
      | .error e => .error e
      | .ok (path,t) => do
        let (loan,_) ← loanAt p x
        let cell ← holdCell p q sites x stop src loan
        if result : t = leaf then return ⟨⟨loan,path⟩,.last carrier cell.down (by rwa [result] at h)⟩
        else throw "different resident field type"
    | y::ys => do
      let m ← next p q sites x y.value.ready src row
      let c ← traverse p q sites stop leaf m.val.ty m.val.slot y ys
      return ⟨c.val,.more carrier m.property c.property⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Residents
