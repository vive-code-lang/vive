-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Locals.Path

namespace Vive.Core.Native.ObjectC.Locals
open Machine (Scope)
open C.Objects.Locals (Block)

inductive Rule (ctx : Scope) : Core.Op → String → String → Block → Prop where
  | copy {x : Source} (v : Selection ctx x place) (dst : ctx.kind i = target v.leaf) (bound : i < ctx.vars.length) :
      Rule ctx (.scalar i (.project x.slot place)) y n (.copy i x v.leaf.layout.size (stage v.leaf) y)
  | borrow {x : Source} (v : Selection ctx x place) (dst : ctx.kind i = .reference v.leaf) (bound : i < ctx.vars.length) :
      Rule ctx (.borrow i x.slot place) y n (.borrow i x v.leaf.layout.size y)
  | cell {x : Source} (parent : Parent ctx x (.array count elem)) (start : x.offset = 0)
      (dst : ctx.kind i = .reference elem) (bound : i < ctx.vars.length) (index_ : ctx.words.arg j = some term) :
      Rule ctx (.borrowCell i x.slot j) y n (.cell i x term count elem.layout.size y n)

def inspect (ctx : Scope) (y n : String) : (op : Core.Op) → (b : Block) → Option (PLift (Rule ctx op y n b))
  | .scalar d (.project src place),.copy i x width storage yes => do
    let sel ← select ctx x place
    if h : d = i ∧ src = x.slot ∧ width = sel.leaf.layout.size ∧ storage = stage sel.leaf ∧ yes = y then
      if dst : ctx.kind i = target sel.leaf ∧ i < ctx.vars.length then
        return ⟨by obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h; exact .copy sel dst.1 dst.2⟩
      else none
    else none
  | .borrow d src place,.borrow i x width yes => do
    let sel ← select ctx x place
    if h : d = i ∧ src = x.slot ∧ width = sel.leaf.layout.size ∧ yes = y then
      if dst : ctx.kind i = .reference sel.leaf ∧ i < ctx.vars.length then
        return ⟨by obtain ⟨rfl,rfl,rfl,rfl⟩ := h; exact .borrow sel dst.1 dst.2⟩
      else none
    else none
  | .borrowCell d src j,.cell i x term count width yes no => do
    let .array _ t ← body (ctx.kind src) | none
    if h : d = i ∧ src = x.slot ∧ width = t.layout.size ∧ yes = y ∧ no = n then
      if match_ : Parent ctx x (.array count t) ∧ x.offset = 0 ∧ ctx.kind i = .reference t ∧
          i < ctx.vars.length ∧ ctx.words.arg j = some term then
        return ⟨by
          obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
          obtain ⟨parent,loc,dst,bound,idx⟩ := match_
          exact .cell parent loc dst bound idx⟩
      else none
    else none
  | _,_ => none

end Vive.Core.Native.ObjectC.Locals
