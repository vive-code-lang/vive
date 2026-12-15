-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Physical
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
  | incomingWindow {e : Elements} (physical : ABI.Physical reg e.element t)
      (src : ctx.kind e.source.slot = .external e.source.slot t) (kind : e.count = none)
      (width : e.width = t.layout.size) (out : ctx.kind i = .section t)
      (start : ctx.words.arg first = some a) (length : ctx.words.arg len = some b) :
      Rule reg ctx (.openSlice i e.source.slot first len) y n (.window i e a b y n)
  | incomingItem {e : Elements} (physical : ABI.Physical reg e.element t)
      (src : ctx.kind e.source.slot = .external e.source.slot t ∨ ctx.kind e.source.slot = .section t)
      (kind : e.count = none) (width : e.width = t.layout.size) (out : ctx.kind i = .element t none)
      (index_ : ctx.words.arg j = some a) (edge : no = some n ∨ no = none) :
      Rule reg ctx (.borrowCell i e.source.slot j) y n (.item i e a y no)
  | window {e : Elements} (shape : Matches reg ctx e t) (out : ctx.kind i = .slice t)
      (start : ctx.words.arg first = some a) (length : ctx.words.arg len = some b) :
      Rule reg ctx (.openSlice i e.source.slot first len) y n (.window i e a b y n)
  | item {e : Elements} (shape : Matches reg ctx e t) (out : ctx.kind i = .reference t) (index_ : ctx.words.arg j = some a) :
      Rule reg ctx (.borrowCell i e.source.slot j) y n (.item i e a y (some n))
  | octets {e : Elements} (shape : Matches reg ctx e (.scalar .octet)) (slice : e.count = none)
      (dst : ctx.address i = some d) (index_ : ctx.words.arg j = some a) :
      Rule reg ctx (.octetLoad i e.source.slot j l) y n (.octets d e a l y n)
  | exchange {e : Elements} (shape : Matches reg ctx e t) (count : e.count = some k) (direct : e.source.indirect = false)
      (val : ctx.kind v = target t) (index_ : ctx.words.arg j = some a) :
      Rule reg ctx (.exchange e.source.slot j v) y n (.exchange e a v y n)
  | whole {e : Elements} (shape : Matches reg ctx e t) (out : ctx.kind i = .slice t)
      (count : e.count = some k) (size : 0 < k) :
      Rule reg ctx (.object (.reborrow i e.source.slot)) y n (.whole i e y)

def inspect (reg : C.Objects.Declarations.Registry) (ctx : Scope) (y n : String) :
    (op : Core.Op) → (act : Action) → Option (PLift (Rule reg ctx op y n act))
  | .object (.reborrow d s), .whole i e yes => do
    let ⟨t,shape⟩ ← matchElements reg ctx e
    let k ← e.count
    if h : d = i ∧ s = e.source.slot ∧ yes = y ∧ ctx.kind i = .slice t ∧ e.count = some k ∧ 0 < k then
      return ⟨by obtain ⟨rfl,rfl,rfl,dst,count,size⟩ := h; exact .whole shape dst count size⟩
    none
  | .openSlice d s first len, .window i e a b yes no => do
    if h : d = i ∧ s = e.source.slot ∧ yes = y ∧ no = n then
      if args : ctx.words.arg first = some a ∧ ctx.words.arg len = some b then
        match dest : ctx.kind i with
        | .section t =>
          let actual ← ABI.physical reg e.element t
          if via : ctx.kind e.source.slot = .external e.source.slot t ∧ e.count = none ∧ e.width = t.layout.size then
            return ⟨by
              obtain ⟨rfl,rfl,rfl,rfl⟩ := h
              exact .incomingWindow actual.down via.1 via.2.1 via.2.2 dest args.1 args.2⟩
          none
        | _ =>
          let ⟨t,kind⟩ ← matchElements reg ctx e
          if shape : ctx.kind i = .slice t then
            return ⟨by obtain ⟨rfl,rfl,rfl,rfl⟩ := h; exact .window kind shape args.1 args.2⟩
          none
      else none
    else none
  | .borrowCell d s j, .item i e a yes no => do
    if h : d = i ∧ s = e.source.slot ∧ yes = y ∧ (no = some n ∨ no = none) ∧ ctx.words.arg j = some a then
      match dest : ctx.kind i with
      | .element t none =>
        let actual ← ABI.physical reg e.element t
        if via : (ctx.kind e.source.slot = .external e.source.slot t ∨ ctx.kind e.source.slot = .section t) ∧
            e.count = none ∧ e.width = t.layout.size then
          return ⟨by
            obtain ⟨rfl,rfl,rfl,edge,arg⟩ := h
            exact .incomingItem actual.down via.1 via.2.1 via.2.2 dest arg edge⟩
        none
      | _ =>
        let ⟨t,kind⟩ ← matchElements reg ctx e
        if shape : ctx.kind i = .reference t ∧ no = some n then
          return ⟨by obtain ⟨rfl,rfl,rfl,_,arg⟩ := h; rw [shape.2]; exact .item kind shape.1 arg⟩
        none
    else none
  | .octetLoad d s j l,.octets dst e a layout yes no => do
    let ⟨t,kind⟩ ← matchElements reg ctx e
    if h : t = .scalar .octet ∧ e.count = none ∧ s = e.source.slot ∧ l = layout ∧
        yes = y ∧ no = n ∧ ctx.address d = some dst ∧ ctx.words.arg j = some a then
      return ⟨by
        obtain ⟨rfl,slice,rfl,rfl,rfl,rfl,output,idx⟩ := h
        exact .octets kind slice output idx⟩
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
