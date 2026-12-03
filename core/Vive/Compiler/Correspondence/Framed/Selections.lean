-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Programs

/-! A place starts at a lexical binding and alternates field lists
    with subscripts. Rebuilding a parsed path recovers every selector,
    coordinate expression and source site exactly. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Token Site)

inductive PlacePath where
  | root (key : Token) (fields : List Token)
  | index (base : PlacePath) (site : Site) (coordinate : Expr) (fields : List Token)

namespace PlacePath

def project (path : PlacePath) (f : Token) : PlacePath :=
  match path with
  | .root n fields => .root n (f::fields)
  | .index p at_ i fields => .index p at_ i (f::fields)

private def select (x : Expr) (fields : List Token) := fields.foldr (fun k e => Expr.field e k) x

def rebuild : PlacePath → Expr
  | .root n fs => select (.name n) fs
  | .index path at_ x fs => select (.index path.rebuild at_ x) fs

private theorem project_rebuild (p : PlacePath) : (p.project f).rebuild = .field p.rebuild f := by
  cases p <;> rfl

def parse : Expr → Option PlacePath
  | .name n => some (.root n [])
  | .field p k => (parse p).map (·.project k)
  | .index p s i => (parse p).map (.index · s i [])
  | _ => none

theorem exact (h : parse e = some p) : p.rebuild = e := by
  induction e using parse.induct generalizing p with
  | case1 n => cases h; rfl
  | case2 e k ih =>
    obtain ⟨q,hit,rfl⟩ := Option.map_eq_some'.mp h
    rw [project_rebuild,ih hit]
  | case3 e s i ih =>
    obtain ⟨q,hit,rfl⟩ := Option.map_eq_some'.mp h
    change Expr.index q.rebuild s i = _
    rw [ih hit]
  | case4 => simp [parse] at h

end PlacePath

structure Subscript where
  kind : String
  element : String
  fields : List String

structure Selected where
  root : String
  steps : Array Subscript
  ty : String

private def PlacePath.resolve : PlacePath → Read (Option Selected)
  | .root key fields => do
    let place := ".".intercalate (key.text :: fields.reverse.map Token.text)
    let some ty ← typeOf place | return none
    return some ⟨← name place,#[],ty⟩
  | .index p _ _ fields => do
    let some base ← p.resolve | return none
    let shapes := (← read).source.environment.shapes
    let some (kind, elem) := shapes.indexed? base.ty | return none
    let fields := fields.reverse.map Token.text
    let ty ← liftM (shapes.project elem fields)
    return some {base with steps := base.steps.push ⟨kind,elem,fields⟩,ty}

def selected? (e : Expr) : Read (Option Selected) := do
  let some path@(.index ..) := PlacePath.parse e | return none
  path.resolve

end Vive.Compiler.Correspondence.Framed
