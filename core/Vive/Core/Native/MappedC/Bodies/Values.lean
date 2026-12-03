-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Context

/-! Compare logical field ordinals, values and tests with their mapped
C selectors and expressions. Each rule states its input requirements. -/
namespace Vive.Core.Native.MappedC.Bodies
open Vive.C.Mapped.Body (Expr Test Element)

inductive Computes (s : Schema) (r : Row) : Op → Nat → Logical → Expr → Prop where
  | set (arg : hasWord r x) : Computes s r (.set d x) d .word (.value x)
  | copy (arg : (i,t) ∈ r) : Computes s r (.scalar d (.copy i)) d t (.value (.reg i))
  | flag (arg : (i,.flag) ∈ r) : Computes s r (.scalar d (.wordOfBool i)) d .word (.fromFlag i)
  | add (a : hasWord r x) (b : hasWord r y) : Computes s r (.bin .add d x y) d .word (.add x y)
  | length (arg : (i,t) ∈ r) (extent : hasLength t) : Computes s r (.len d i) d .word (.length i)
  | field (arg : (i,.host (.record name)) ∈ r) (mapping : s.field name j = some f) :
      Computes s r (.host (.field d i name f.name j)) d f.ty (.field i f.select)

structure Assignment (s : Schema) (r : Row) (op : Op) where
  dst : Nat
  sort : Logical
  rhs : Expr
  computes : Computes s r op dst sort rhs

private def typed (r : Row) (i : Nat) : Option {t // (i,t) ∈ r} := do
  let t ← r.lookup i
  if h : (i,t) ∈ r then some ⟨t,h⟩ else none

def assignment? (s : Schema) (r : Row) : (op : Op) → Option (Assignment s r op)
  | .set d x => if h : hasWord r x then some ⟨d,_,_,.set h⟩ else none
  | .scalar d (.copy i) => do
    let ⟨t,h⟩ ← typed r i
    return ⟨d,t,_,.copy h⟩
  | .scalar d (.wordOfBool i) => if h : (i,.flag) ∈ r then some ⟨d,_,_,.flag h⟩ else none
  | .bin .add d a b =>
    if h : hasWord r a ∧ hasWord r b then some ⟨d,_,_,.add h.1 h.2⟩ else none
  | .len d i => do
    let ⟨t,h⟩ ← typed r i
    if l : hasLength t then some ⟨d,_,_,.length h l⟩ else none
  | .host (.field d i name fld j) =>
    match mapping : s.field name j with
    | some f =>
      if h : (i,.host (.record name)) ∈ r ∧ f.name = fld then
        some ⟨d,f.ty,.field i f.select,h.2 ▸ .field h.1 mapping⟩
      else none
    | none => none
  | _ => none

inductive Decides (r : Row) : Op → Test → Prop where
  | cmp (a : hasWord r x) (b : hasWord r y) : Decides r (.cmp op x y) (.cmp op x y)
  | text (a : (x,.host .text) ∈ r) (b : (y,.host .text) ∈ r) : Decides r (.host (.textEq x y)) (.equal x y)

def condition? (r : Row) : (op : Op) → Option {test // Decides r op test}
  | .cmp _ a b => if h : hasWord r a ∧ hasWord r b then some ⟨_,.cmp h.1 h.2⟩ else none
  | .host (.textEq a b) =>
    if h : (a,.host .text) ∈ r ∧ (b,.host .text) ∈ r then some ⟨_,.text h.1 h.2⟩ else none
  | _ => none

structure Access (s : Schema) (r : Row) (src : Nat) (idx : Arg) where
  kind : HostView.Element
  physical : Element
  member : (src,.host (.slice kind)) ∈ r
  expected : s.element kind = some physical
  index : hasWord r idx

def access? (s : Schema) (r : Row) (src : Nat) (idx : Arg) : Option (Access s r src idx) := do
  let .host (.slice e) ← r.lookup src | none
  if h : (src,.host (.slice e)) ∈ r ∧ hasWord r idx then
    match h' : s.element e with
    | some elem => return ⟨e,elem,h.1,h',h.2⟩
    | none => none
  else none

end Vive.Core.Native.MappedC.Bodies
