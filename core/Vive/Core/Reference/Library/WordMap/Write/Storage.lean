-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Write.Case
import Vive.Core.Reference.Library.WordMap.Storage

/-! The claimed effect of the selected slot instruction is a complete
    pair insertion or a replacement of the stored value in place. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Write

open Adapter
variable {s : Case} {f : Frame}

theorem current (x : Sample s) : (env x).object (.atom (ready s)) = x.r.next.storage := by
  unfold ready
  cases e : s.moves
  · rw [(x.stayed e).1]; rfl
  · rfl

private theorem cursor (x : Sample s) :
    (env x).scalar (position s) = (x.r.next.cursor x.r.key).toUInt64 := by
  unfold position
  cases e : s.moves
  · rw [(x.stayed e).1]; rfl
  · rfl

private theorem add (x : Sample s) (can : s.ok) (fresh : s ≠ .hit)
    (cells : f.object? a = some (.atom (ready s))) (item : f.object? slot = some (bucket .value))
    (pos : f.number? arg = some (.ref (position s))) :
    runOp policy ((env x).slots f) m (.sput a arg slot) =
      .ok ⟨true,(env x).slots ((f.set! slot .vacant).set! a (store .written)),m⟩ := by
  let frame := (env x).slots f
  let t := x.r.next
  let k := x.r.key
  have v : t.Valid := x.r.prepared.1
  have held : liveAt frame a = .ok t.storage := by rw [←current x]; exact (env x).held cells
  have value : liveAt frame slot = .ok x.r.item.record := (env x).held item
  have index : readArg frame arg = .ok (t.cursor k).toUInt64 := by rw [←cursor x]; exact (env x).arg pos
  have nz : t.width ≠ 0 := (x.r.accepts (x.ok.trans can)).nz
  have absent : t.get k = none := (x.r.prepared.2.2 k).trans (x.miss fresh)
  have hole : t.at? (t.cursor k) = none := by rw [v.terminal,absent]; rfl
  rw [Table.give held index (v.cursor_fit _) (v.cursor_lt nz _) hole value,Env.put,Env.put]
  rfl

private theorem existing (x : Sample .hit) :
    x.r.table.at? (x.r.table.cursor x.r.key) = some ⟨x.r.key,x.r.old⟩ := by
  rw [x.r.valid.terminal,x.resident]
  rfl

private theorem borrow (x : Sample .hit) (cells : f.object? a = some (.atom .original))
    (pos : f.number? arg = some (.ref .pos)) :
    runOp policy ((env x).slots f) m (.borrowCell dst a arg) =
      .ok ⟨true,(env x).slots (f.set! dst (.object (.ref (bucket .old)))),m⟩ := by
  let slots := (env x).slots f
  have got : liveAt slots a = .ok x.r.table.storage := (env x).held cells
  have index : readArg slots arg = .ok (x.r.table.cursor x.r.key).toUInt64 := (env x).arg pos
  rw [Table.borrow got index (x.r.valid.cursor_fit _),existing x,Env.put]
  rfl

private theorem exchange (x : Sample .hit) (cells : f.object? a = some (.atom .original))
    (pos : f.number? arg = some (.ref .pos)) (item : f[slot]? = some (reg .value)) :
    runOp policy ((env x).slots f) m (.exchangeField a arg 2 slot) =
      .ok ⟨true,(env x).slots ((f.set! a (store .written)).set! slot (reg .old)),m⟩ := by
  let slots := (env x).slots f
  have got : liveAt slots a = .ok x.r.table.storage := (env x).held cells
  have index : readArg slots arg = .ok (x.r.table.cursor x.r.key).toUInt64 := (env x).arg pos
  have value : liveAt slots slot = .ok (.word x.r.value) := (env x).live item rfl
  have updated : (env x).value (store .written) = some (x.r.table.add x.r.item).storage := by
    change some (x.r.next.add x.r.item).storage = _
    rw [(x.stayed rfl).1]
  rw [Table.exchange got index (x.r.valid.cursor_fit _) (existing x) value,Env.put,Env.put,updated]
  rfl

def primitive (s : Case) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env (s := s)) op f m) := match op with
  | .slen dst i =>
    if h : f.object? i = some (.atom .original) then
      some ⟨true,f.set! dst (reg .count),m,fun x => by
        have live : liveAt ((env x).slots f) i = .ok x.r.table.storage := (env x).held h
        simp only [runOp,Table.indexed live,Env.put,bind,Except.bind,pure,Except.pure]; rfl⟩
    else none
  | .sput a i b =>
    if h : s.ok ∧ s ≠ .hit ∧ f.object? a = some (.atom (ready s)) ∧
        f.object? b = some (bucket .value) ∧ f.number? i = some (.ref (position s)) then
      some ⟨true,(f.set! b .vacant).set! a (store .written),m,fun x => by
        obtain ⟨p,n,c,it,pos⟩ := h
        exact add x p n c it pos⟩
    else none
  | .borrowCell dst a i =>
    if h : s = .hit ∧ f.object? a = some (.atom .original) ∧ f.number? i = some (.ref .pos) then
      some ⟨true,f.set! dst (.object (.ref (bucket .old))),m,fun x => by
        obtain ⟨rfl,cell,idx⟩ := h
        exact borrow x cell idx⟩
    else none
  | .exchangeField a i 2 b =>
    if h : s = .hit ∧ f.object? a = some (.atom .original) ∧ f.number? i = some (.ref .pos) ∧
        f[b]? = some (reg .value) then
      some ⟨true,(f.set! a (store .written)).set! b (reg .old),m,fun x => by
        obtain ⟨rfl,cell,pos,item⟩ := h
        exact exchange x cell pos item⟩
    else none
  | op => structured? values op f m

end Write

end Vive.Core.Reference.Library.WordMap
