-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Premises
import Vive.Core.Native.ObjectC.Physical
import Vive.Core.Native.ObjectC.Locals.Rule

namespace Vive.Core.Native.ObjectC.Arrays
open Analysis (Premises)
open Analysis.Premises (matches?)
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
  Premises.witness? (Matches.mk physical.down)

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
  | .object (.reborrow _ src), .whole _ e _ => do
    let ⟨_,kind⟩ ← matchElements reg ctx e
    let ⟨_,count⟩ ← e.count.attach
    if h : src = e.source.slot then h.symm ▸ matches? _ (fun out => Rule.whole kind out count)
    else none
  | .openSlice dst src .., .window _ e a b .. => do
    if h : src = e.source.slot then
      match ctx.kind dst with
      | .section t =>
        let actual ← ABI.physical reg e.element t
        h.symm ▸ matches? _ (Rule.incomingWindow (e := e) (a := a) (b := b) actual.down)
      | _ =>
        let ⟨_,kind⟩ ← matchElements reg ctx e
        h.symm ▸ matches? _ (Rule.window (a := a) (b := b) kind)
    else none
  | .borrowCell dst src _, .item _ e a _ no => do
    if h : src = e.source.slot then
      match ctx.kind dst with
      | .element t none =>
        let actual ← ABI.physical reg e.element t
        h.symm ▸ matches? _ (Rule.incomingItem (e := e) (a := a) (no := no) actual.down)
      | _ =>
        let ⟨_,kind⟩ ← matchElements reg ctx e
        h.symm ▸ matches? _ (Rule.item (a := a) kind)
    else none
  | .octetLoad _ src ..,.octets dst e a .. => do
    let ⟨.scalar .octet,kind⟩ ← matchElements reg ctx e | none
    if h : src = e.source.slot then h.symm ▸ matches? _ (Rule.octets (d := dst) (a := a) kind)
    else none
  | .exchange src .., .exchange e a .. => do
    let ⟨_,kind⟩ ← matchElements reg ctx e
    let ⟨_,count⟩ ← e.count.attach
    if h : src = e.source.slot then h.symm ▸ matches? _ (Rule.exchange (a := a) kind count)
    else none
  | _,_ => none

end Vive.Core.Native.ObjectC.Arrays
