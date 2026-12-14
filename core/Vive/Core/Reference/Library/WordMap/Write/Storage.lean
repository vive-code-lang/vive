-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Write.Case
import Vive.Core.Reference.Library.WordMap.Storage

/-! The claimed effect of the selected slot instruction is a complete
    pair insertion or a replacement of the stored value in place. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Write

open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K] {s : Case} {q : Operation} {f : Frame}

theorem current (x : Sample s K) : (env q x).object (.atom (ready s)) = x.r.next.storage (x.r.contents q) := by
  unfold ready
  cases e : s.moves
  · rw [(x.stayed e).1]; rfl
  · rfl

private theorem cursor (x : Sample s K) :
    (env q x).scalar (position s) = (x.r.next.cursor x.r.key).toUInt64 := by
  unfold position
  cases e : s.moves
  · rw [(x.stayed e).1]; rfl
  · rfl

private theorem add (x : Sample s K) (can : s.ok) (fresh : s ≠ .hit)
    (cells : f.object? a = some (.atom (ready s))) (item : f.object? slot = some (bucket q))
    (pos : f.number? arg = some (.ref (position s))) :
    runOp policy ((env q x).slots f) m (.sput a arg slot) =
      .ok ⟨true,(env q x).slots ((f.set! slot .vacant).set! a (store .written)),m⟩ := by
  let frame := (env q x).slots f
  let t := x.r.next
  let k := x.r.key
  have v : t.Valid := x.r.prepared.1
  have held : liveAt frame a = .ok (t.storage (x.r.contents q)) := by rw [←current x]; exact (env q x).held cells
  have value : liveAt frame slot = .ok (x.r.item.record (x.r.contents q)) := by
    have keep : x.r.key=x.r.query := QueryKey.fresh x.r.invariant _ (x.miss fresh)
    have same : (env q x).object (bucket q) = x.r.item.record (x.r.contents q) := by
      change Value.record [.word _, KeyForm.stored x.r.query,_] =
        Value.record [.word _, KeyForm.stored x.r.key,_]
      rw [keep]
      cases q <;> rfl
    rw [←same];exact (env q x).held item
  have index : readArg frame arg = .ok (t.cursor k).toUInt64 := by rw [←cursor x]; exact (env q x).arg pos
  have nz : t.width ≠ 0 := (x.r.accepts (x.ok.trans can)).nz
  have absent : t.get k = none := (x.r.prepared.2.2 k).trans (x.miss fresh)
  have hole : t.at? (t.cursor k) = none := by rw [v.terminal,absent]; rfl
  rw [Table.give held index (v.cursor_fit _) (v.cursor_lt nz _) hole value,Env.put,Env.put]
  rfl

private theorem existing (x : Sample .hit K) :
    x.r.table.at? (x.r.table.cursor x.r.key) = some ⟨x.r.key,x.r.old⟩ := by
  rw [x.r.valid.terminal,x.resident]
  rfl

private theorem exchange (x : Sample .hit K) (cells : f.object? a = some (.atom .original))
    (pos : f.number? arg = some (.ref .pos)) (item : f[slot]? = some (store .proposal)) :
    runOp policy ((env q x).slots f) m (.exchangeField a arg 2 slot) =
      .ok ⟨true,(env q x).slots ((f.set! a (store .written)).set! slot (store .resident)),m⟩ := by
  let slots := (env q x).slots f
  have got : liveAt slots a = .ok (x.r.table.storage (x.r.contents q)) := (env q x).held cells
  have index : readArg slots arg = .ok (x.r.table.cursor x.r.key).toUInt64 := (env q x).arg pos
  have value : liveAt slots slot = .ok ((x.r.contents q) ⟨x.r.key,x.r.value⟩) := (env q x).live item rfl
  have updated : (env q x).value (store .written) = some ((x.r.table.add x.r.item).storage (x.r.contents q)) := by
    change some ((x.r.next.add x.r.item).storage (x.r.contents q)) = _
    rw [(x.stayed rfl).1]
  rw [Table.exchange got index (x.r.valid.cursor_fit _) (existing x) value,Env.put,Env.put,updated]
  rfl

def primitive (q : Operation) (s : Case) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env (K:=K) q (s := s)) op f m) := match op with
  | .slen dst i =>
    if h : f.object? i = some (.atom .original) then
      some ⟨true,f.set! dst (reg .count),m,fun x => by
        have live : liveAt ((env q x).slots f) i = .ok (x.r.table.storage (x.r.contents q)) := (env q x).held h
        simp only [runOp,Table.indexed live,Env.put,bind,Except.bind,pure,Except.pure]; rfl⟩
    else none
  | .sput a i b =>
    if h : s.ok ∧ s ≠ .hit ∧ f.object? a = some (.atom (ready s)) ∧
        f.object? b = some (bucket q) ∧ f.number? i = some (.ref (position s)) then
      some ⟨true,(f.set! b .vacant).set! a (store .written),m,fun x => by
        obtain ⟨p,n,c,it,pos⟩ := h
        exact add x p n c it pos⟩
    else none
  | .exchangeField a i 2 b =>
    if h : s = .hit ∧ f.object? a = some (.atom .original) ∧ f.number? i = some (.ref .pos) ∧
        f[b]? = some (store .proposal) then
      some ⟨true,(f.set! a (store .written)).set! b (store .resident),m,fun x => by
        obtain ⟨rfl,cell,pos,item⟩ := h
        exact exchange x cell pos item⟩
    else none
  | .drop i =>
    if h : f.object? i = some (.atom .proposal) ∧ m=0 then
      some ⟨true,f.set! i .vacant,2,fun x => by
        simp only [runOp,(env q x).held h.1,h.2,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else if h : f.object? i = some (.atom .resident) ∧ m=0 then
      some ⟨true,f.set! i .vacant,3,fun x => by
        simp only [runOp,(env q x).held h.1,h.2,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else if h : f.object? i = some (.atom .query) ∧ (m=0 ∨ m=2 ∨ m=3) then
      some ⟨true,f.set! i .vacant,if m=0 then 4 else m+3,fun x => by
        simp only [runOp,(env q x).held h.1,Env.put,bind,Except.bind,pure,Except.pure]
        rcases h.2 with rfl | rfl | rfl <;> rfl⟩
    else structured? (values q) (.drop i) f m
  | op => structured? (values q) op f m

end Write

end Vive.Core.Reference.Library.WordMap
