-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Locals.Rule

namespace Vive.Core.Native.ObjectC.Arrays
open Machine (Scope)
open Reference.ObjectCodec (aligned)
open C.Objects.Arrays (Elements Action)
open Locals (Parent target)

private def category : Machine.Kind → Option ObjectShape
  | .object (.array _ t) | .reference (.array _ t) | .slice t => some t
  | _ => none

def basis (ctx : Scope) (e : Elements) (t : ObjectShape) : Prop :=
  match e.count with
  | some n => Parent ctx e.source (.array n t) ∧ e.source.offset = 0
  | none => ctx.kind e.source.slot = .slice t

instance : Decidable (basis ctx e t) := by unfold basis; split <;> infer_instance

structure Matches (reg : C.Objects.Declarations.Registry) (ctx : Scope) (e : Elements) (t : ObjectShape) : Prop where
  physical : ABI.Physical reg e.element t
  extent : e.width = t.layout.size
  storage : C.Objects.Storage.named e.element = stage t
  parent : basis ctx e t
  valid : aligned t
  size : e.count.all fun k => decide (Machine.sized t k)

def matchElements (reg : C.Objects.Declarations.Registry) (ctx : Scope) (e : Elements) :
    Option {t // Matches reg ctx e t} := do
  let t ← category (ctx.kind e.source.slot)
  let physical ← ABI.physical reg e.element t
  if h : e.width = t.layout.size ∧ C.Objects.Storage.named e.element = stage t ∧ basis ctx e t ∧ aligned t ∧
      e.count.all (fun k => decide (Machine.sized t k)) then
    return ⟨t,physical.down,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  none

def second : Core.Op → Option Nat
  | .exchange _ _ i => some i
  | _ => none

inductive Rule (reg : C.Objects.Declarations.Registry) (ctx : Scope) : Core.Op → String → String → Action → Prop where
  | window {e : Elements} (shape : Matches reg ctx e t) (out : ctx.kind i = .slice t)
      (start : ctx.words.arg first = some a) (length : ctx.words.arg len = some b) :
      Rule reg ctx (.openSlice i e.source.slot first len) y n (.window i e a b y n)
  | item {e : Elements} (shape : Matches reg ctx e t) (out : ctx.kind i = .reference t) (index_ : ctx.words.arg j = some a) :
      Rule reg ctx (.borrowCell i e.source.slot j) y n (.item i e a y n)
  | exchange {e : Elements} (shape : Matches reg ctx e t) (count : e.count = some k) (direct : e.source.indirect = false)
      (val : ctx.kind v = target t) (index_ : ctx.words.arg j = some a) :
      Rule reg ctx (.exchange e.source.slot j v) y n (.exchange e a v y n)

def inspect (reg : C.Objects.Declarations.Registry) (ctx : Scope) (y n : String) :
    (op : Core.Op) → (act : Action) → Option (PLift (Rule reg ctx op y n act))
  | .openSlice d s first len, .window i e a b yes no => do
    let ⟨t,kind⟩ ← matchElements reg ctx e
    if h : d = i ∧ s = e.source.slot ∧ yes = y ∧ no = n then
      if shape : ctx.kind i = .slice t ∧ ctx.words.arg first = some a ∧ ctx.words.arg len = some b then
        return ⟨by obtain ⟨rfl,rfl,rfl,rfl⟩ := h; exact .window kind shape.1 shape.2.1 shape.2.2⟩
    none
  | .borrowCell d s j, .item i e a yes no => do
    let ⟨t,kind⟩ ← matchElements reg ctx e
    if h : d = i ∧ s = e.source.slot ∧ yes = y ∧ no = n then
      if shape : ctx.kind i = .reference t ∧ ctx.words.arg j = some a then
        return ⟨by obtain ⟨rfl,rfl,rfl,rfl⟩ := h; exact .item kind shape.1 shape.2⟩
    none
  | .exchange s j v, .exchange e a val yes no => do
    let ⟨t,kind⟩ ← matchElements reg ctx e
    if h : v = val ∧ s = e.source.slot ∧ yes = y ∧ no = n then
      if shape : e.count.isSome ∧ e.source.indirect = false ∧ ctx.kind val = target t ∧ ctx.words.arg j = some a then
        return ⟨by
          obtain ⟨rfl,rfl,rfl,rfl⟩ := h
          obtain ⟨_,count⟩ := Option.isSome_iff_exists.mp shape.1
          exact .exchange kind count shape.2.1 shape.2.2.1 shape.2.2.2⟩
    none
  | _,_ => none

end Vive.Core.Native.ObjectC.Arrays
