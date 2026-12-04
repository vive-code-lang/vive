-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Keyed
import Vive.Core.Reference.Library.Collection.Separator.Finish
import Vive.Core.Reference.Library.Collection.Separator.Parts
import Vive.Core.Reference.Library.Call
import Vive.Compiler.Correspondence.Equality

/-! The selected equal-key split specializes a private
    search with generated key equality and ordinary finish.
    Its two loop entries share the same logical pending probe. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Splitting.Equal
open Reference Reference.Library
open Collection.Separator

private def cmp (name : String) : Op := .call name [] [6,2,17] []
def clone := [9,10,11,12,13]
def fields := [8,15,14,17]
def code (key finish : String) : List Instr := [
  .step (.unpack 1 [8]) 1 1,.step (.unpack 8 clone) 2 2,
  .step (.cmp .eq (.reg 11) (.lit 0)) 36 3,.step (.bin .xor 14 (.reg 12) (.reg 3)) 4 4,
  .step (.select .eq 15 (.reg 14) (.lit 0) (.reg 9) (.reg 10)) 5 5,
  .step (.select .eq 16 (.reg 11) (.lit 1) (.reg 13) (.lit 0)) 6 6,
  .step (.set 17 (.lit 0)) 7 7,.step (.cmp .eq (.reg 16) (.lit 1)) 38 8,
  .step (.cmp .eq (.reg 14) (.lit 0)) 40 19,.step (.openSlice 7 0 (.lit 0) (.reg 10)) 10 33,
  .step (.borrowCell 6 7 (.reg 15)) 11 17,.step (.set 17 (.lit 1)) 12 12,.step (cmp key) 13 13,
  .step (.drop 6) 14 14,.step (.cmp .eq (.reg 17) (.lit 0)) 15 17,
  .step (.bin .add 15 (.reg 15) (.lit 1)) 16 16,.jump 10,.step (.drop 7) 18 18,.jump 26,
  .step (.cmp .lt (.reg 9) (.reg 15)) 20 42,.step (.bin .sub 15 (.reg 15) (.lit 1)) 21 21,
  .step (.borrowCell 6 0 (.reg 15)) 22 44,.step (.set 17 (.lit 1)) 23 23,.step (cmp key) 24 24,
  .step (.drop 6) 25 25,.step (.cmp .eq (.reg 17) (.lit 0)) 19 46,
  .step (.pack 8 clone) 27 27,.step (.pack 5 fields) 28 28,
  .step (.call finish [] [0,5,1,4] []) 29 30,.ret true,.step (.unpack 5 fields) 31 31,
  .step (.pack 1 [8]) 32 32,.ret false,.step (.pack 8 clone) 34 34,.step (.pack 1 [8]) 35 35,.ret false,
  .step (.endLoans [7]) 37 37,.jump 33,.step (.endLoans [7]) 39 39,.jump 26,
  .step (.endLoans [7]) 41 41,.jump 9,.step (.endLoans [7]) 43 43,.jump 26,
  .step (.endLoans [7]) 45 45,.jump 33,.step (.endLoans [7]) 47 47,.jump 26]
abbrev Plan := StructuralKeys.Plan
structure Reader (rs : List Record) (ty : Ty) (p : Checked) (q : CheckedProc) where
  equal : Library.Worker p (fun t=>StructuralKeys.Witness rs p t .equalRef ty)
  close : Library.Worker p (Adapter.Implementation Scan.finish p)
  body : Body q (code equal.name close.name) 13
abbrev Reader.key (b : Reader rs ty p q) := b.equal.cert.plan
def read? (rs : List Record) (ty : Ty) (p : Checked) (q : CheckedProc) : Option (Reader rs ty p q) := do
  let eq ← Library.Worker.find? p q 12 (fun t=>(StructuralKeys.inspect rs p t .equalRef ty).toOption)
  let close ← Library.Worker.find? p q 28 (finish? p)
  let body ← body? q (code eq.name close.name) 13
  return ⟨eq,close,body.down⟩
abbrev val (n : Nat) := word n.toUInt64
abbrev bit (b : Bool) := val (flag b)
def last (b : Bounds) := bit (decide b.last)
def view (b : Bounds) := Collection.Store.slice b.source.data
def window (b : Bounds) := Value.slice b.source.data.array b.source.data.start (b.source.data.start+b.high)
def root (b : Bounds) (back : Bool) := if back then none else some (window b)
def loc (back : Bool) := if back then 19 else 10
def askPC (back : Bool) := if back then 23 else 12
def answerPC (back : Bool) := if back then 24 else 13
structure Context where
  needle : Value
  other : Bool
namespace Context
variable (ctx : Context)
def key := Value.reference ctx.needle
def pred (k : Plan) : Predicate := fun _ v=>StructuralKeys.bit (k.same v ctx.needle)
def valid (b : Bounds) (k : Plan) := k.Ready ctx.needle ∧ ∀ i,b.inside i → k.Ready (b.source.element i)
def args (b : Bounds) (it : Value) (part : Option Value) := #[some (view b),some it,some ctx.key,bit ctx.other,part]
def input (b : Bounds) := ctx.args b b.role none
def out (s : Scan) := ctx.args s.bounds s.out.role (some s.piece.descriptor)
def slots (b : Bounds) (it part scan item win bd lo hi left rev cap back pos end_ matched : Option Value) :=
  #[some (view b),it,some ctx.key,bit ctx.other,part,scan,item,win,bd,lo,hi,left,rev,cap,back,pos,end_,matched]
def shell (b : Bounds) (it part scan bd back pos end_ matched : Option Value) :=
  ctx.slots b it part scan none none bd none none none none none back pos end_ matched
def layout (b : Bounds) (back pos end_ matched : Option Value) (win item : Option Value := none) :=
  ctx.slots b none none none item win none (val b.low) (val b.high) (val b.left) (bit b.reverse) (bit b.cap) back pos end_ matched
def start (b : Bounds) := ctx.shell b b.role none none none none none none none
def bounds (b : Bounds) := ctx.shell b none none none b.token none none none none
def begin_ (b : Bounds) := ctx.layout b none none none none
def work (b : Bounds) (back : Bool) (pos : Nat) (h : Bool) (win item : Option Value := none) :=
  ctx.layout b (bit back) (val pos) (last b) (bit h) win item
def emit (s : Scan) := ctx.work s.bounds s.back s.pos s.hit
def current (s : Scan) := ctx.work s.bounds s.back s.pos false (root s.bounds s.back)
def located (t : Probe) (h : Bool) := ctx.work t.bounds t.back t.index h (root t.bounds t.back)
def ready (t : Probe) (h : Bool) := ctx.work t.bounds t.back t.index h (root t.bounds t.back) (some (.reference t.item))
def wrapped (s : Scan) := ctx.shell s.bounds none none none s.bounds.token (bit s.back) (val s.pos) (last s.bounds) (bit s.hit)
def called (s : Scan) := ctx.shell s.bounds none none s.role none none none (last s.bounds) none
def finished (s : Scan) := ctx.shell s.bounds s.out.role s.piece.descriptor none none none none (last s.bounds) none
end Context
def runAt (p : Checked) (q : CheckedProc) (b : Bounds) (pc : Nat) (slots : Slots) (tag : Bool) (out : Slots) :=
  ∃ n,Returns p b.source.policy n ⟨q,pc,slots⟩ b.source.mem tag out b.source.mem
def link (p : Checked) (q : CheckedProc) (b : Bounds) (pc : Nat) (slots : Slots) (dest : Nat) (target : Slots) :=
  ∃ k,∀ n,run p b.source.policy q b.source.mem (n+k) pc slots=run p b.source.policy q b.source.mem n dest target
theorem runAt.before {target : Slots} {flag : Bool} (h : runAt p q b dest target flag out) (jump : link p q b pc slots dest target) :
    runAt p q b pc slots flag out := by
  obtain ⟨n,h⟩:=h;obtain ⟨k,jump⟩:=jump;exact ⟨_,h.before (jump n)⟩
theorem link.trans (h : link p q b a x c y) (k : link p q b c y d z) : link p q b a x d z := by
  obtain ⟨n,h⟩:=h;obtain ⟨t,k⟩:=k;exact ⟨t+n,fun l=>by rw [←Nat.add_assoc,h,k]⟩
end Splitting.Equal

end ViveProofs.Libraries.Authored
