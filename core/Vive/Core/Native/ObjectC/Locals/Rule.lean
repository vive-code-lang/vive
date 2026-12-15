-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Locals.Construction

namespace Vive.Core.Native.ObjectC.Locals
open Machine (Scope)
open C.Objects.Locals (Block)

def reads : ScalarInstr → Option (Nat × PlacePath)
  | .copy src => some (src,plain)
  | .project src path_ => some (src,path_)
  | _ => none

def cellEdge (count : Nat) (index : Arg) (failure : String) : Option String → Bool
  | some label => label == failure
  | none => match index with | .lit i => i.toNat < count | .reg _ => false

inductive Rule (ctx : Scope) : Core.Op → String → String → Block → Prop where
  | move {x : Source} (v : Selection ctx x plain) (dst : ctx.kind i = target v.leaf) :
      Rule ctx (.move x.slot i) y n (.copy i x v.leaf.layout.size (stage v.leaf) y)
  | flag (dst : ctx.kind i = .number .flag) :
      Rule ctx (.scalar i (.boolSet b)) y n (.flag i b y)
  | pack (form : Construction ctx i xs width pieces) : Rule ctx (.pack i xs) y n (.build i width pieces y)
  | fill (form : Construction ctx i (List.replicate count x) width pieces) :
      Rule ctx (.object (.fill i x count)) y n (.build i width pieces y)
  | incoming {x : Source} (from_ : reads expr = some (x.slot,place))
      (src : ctx.kind x.slot = .element t) (via : place.indirect ∧ x.indirect)
      (ok : Reference.ObjectCodec.aligned t) (path_ : Reference.ObjectCodec.Path t place.fieldsRev.reverse leaf x.offset)
      (dst : ctx.kind i = target leaf) :
      Rule ctx (.scalar i expr) y n (.copy i x leaf.layout.size (stage leaf) y)
  | copy {x : Source} (from_ : reads expr = some (x.slot,place)) (v : Selection ctx x place) (dst : ctx.kind i = target v.leaf) :
      Rule ctx (.scalar i expr) y n (.copy i x v.leaf.layout.size (stage v.leaf) y)
  | borrow {x : Source} (v : Selection ctx x place) (dst : ctx.kind i = .reference v.leaf) :
      Rule ctx (.borrow i x.slot place) y n (.borrow i x v.leaf.layout.size y)
  | address {x : Source} (direct : x.indirect = false) (whole : x.offset = 0)
      (source : ctx.scalar x.slot t) (dst : ctx.kind i = .reference (.scalar t)) :
      Rule ctx (.borrow i x.slot plain) y n (.borrow i x (ObjectShape.scalar t).layout.size y)
  | cell {x : Source} (parent : Parent ctx x (.array count elem)) (start : x.offset = 0)
      (dst : ctx.kind i = .reference elem) (index_ : ctx.words.arg j = some term)
      (test : cellEdge count j n no) :
      Rule ctx (.borrowCell i x.slot j) y n (.cell i x term count elem.layout.size y no)

def inspect (ctx : Scope) (y n : String) : (op : Core.Op) → (b : Block) → Option (PLift (Rule ctx op y n b))
  | .move src d,.copy i x width storage yes => do
    let sel ← select ctx x plain
    if h : d = i ∧ src = x.slot ∧ width = sel.leaf.layout.size ∧ storage = stage sel.leaf ∧ yes = y then
      if dst : ctx.kind i = target sel.leaf then
        return ⟨by obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h; exact .move sel dst⟩
      else none
    else none
  | .scalar d (.boolSet v),.flag i val yes =>
    if h : d = i ∧ v = val ∧ yes = y ∧ ctx.kind i = .number .flag then
      some ⟨by obtain ⟨rfl,rfl,rfl,kind_⟩ := h; exact .flag kind_⟩
    else none
  | .pack d fields,.build i width ps yes => do
    if h : d = i ∧ yes = y then
      let made ← construct ctx i fields width ps
      return ⟨by obtain ⟨rfl,rfl⟩ := h; exact .pack made⟩
    else none
  | .object (.fill d src count),.build i width ps yes => do
    if h : d = i ∧ yes = y then
      let made ← construct ctx i (List.replicate count src) width ps
      return ⟨by obtain ⟨rfl,rfl⟩ := h; exact .fill made⟩
    else none
  | .scalar d expr,.copy i x width storage yes =>
    match found : reads expr with
    | none => none
    | some (src,place) => do
      match kind_ : ctx.kind x.slot with
      | .element t =>
        let chosen ← path t place.fieldsRev.reverse
        if h : d = i ∧ src = x.slot ∧ width = chosen.leaf.layout.size ∧ storage = stage chosen.leaf ∧ yes = y then
          if via : place.indirect ∧ x.indirect ∧ chosen.offset = x.offset ∧ Reference.ObjectCodec.aligned t then
            if dst : ctx.kind i = target chosen.leaf then
              return ⟨by
                obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
                exact .incoming found kind_ ⟨via.1,via.2.1⟩ via.2.2.2 (via.2.2.1 ▸ chosen.path) dst⟩
        none
      | _ => do
        let sel ← select ctx x place
        if h : d = i ∧ src = x.slot ∧ width = sel.leaf.layout.size ∧ storage = stage sel.leaf ∧ yes = y then
          if dst : ctx.kind i = target sel.leaf then
            return ⟨by obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h; exact .copy found sel dst⟩
          else none
        else none
  | .borrow d src place,.borrow i x width yes => do
    if h : d = i ∧ src = x.slot ∧ yes = y then
      if let some sel := select ctx x place then
        if hit : width = sel.leaf.layout.size ∧ ctx.kind i = .reference sel.leaf then
          return ⟨by obtain ⟨rfl,rfl,rfl⟩ := h; obtain ⟨rfl,dst⟩ := hit; exact .borrow sel dst⟩
      match place,dst : ctx.kind i with
      | ⟨false,[]⟩,.reference (.scalar t) =>
        if hit : width = (ObjectShape.scalar t).layout.size ∧
            x.indirect = false ∧ x.offset = 0 ∧ ctx.scalar x.slot t then
          return ⟨by obtain ⟨rfl,rfl,rfl⟩ := h; obtain ⟨rfl,via,off,ty⟩ := hit; exact .address via off ty dst⟩
        else none
      | _,_ => none
    else none
  | .borrowCell d src j,.cell i x term count width yes no => do
    let .array _ t ← body (ctx.kind src) | none
    if h : d = i ∧ src = x.slot ∧ width = t.layout.size ∧ yes = y ∧ cellEdge count j n no then
      if match_ : Parent ctx x (.array count t) ∧ x.offset = 0 ∧ ctx.kind i = .reference t ∧
          ctx.words.arg j = some term then
        return ⟨by
          obtain ⟨rfl,rfl,rfl,rfl,test⟩ := h
          obtain ⟨parent,loc,dst,idx⟩ := match_
          exact .cell parent loc dst idx test⟩
      else none
    else none
  | _,_ => none

end Vive.Core.Native.ObjectC.Locals
