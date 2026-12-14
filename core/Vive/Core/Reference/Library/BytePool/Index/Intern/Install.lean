-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Index.Intern.Rollback
import Vive.Core.Reference.Library.BytePool.Index.Intern.Frame

namespace Vive.Core.Reference.Library.BytePool.Index.Intern
open Machine Adapter

def primitive (cached : Bool) (s : Phase) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (world cached s) op f m) :=
  match op with
  | .slen dst i =>
    if h : f.object? i=some (.atom .cells) then
      some ⟨true,f.set! dst (scalar .count),m,fun a => by
        have live : liveAt ((world cached s a).slots f) i=.ok (a.x.t.backing fields) := (world cached s a).held h
        simp only [runOp,WordMap.Backing.indexed live,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | .sput i pos j =>
    if h : s.placed ∧ f.object? i=some (.atom .resized) ∧ f.number? pos=some (.ref .dest) ∧
        f.object? j=some (row .count) then
      some ⟨true,(f.set! j .vacant).set! i (atom .written),m,fun a => by
        obtain ⟨yes,src,ptr,entry_⟩ := h
        let e := world cached s a
        have cells : liveAt (e.slots f) i=.ok (a.x.write.next.backing fields) := e.held src
        have idx : readArg (e.slots f) pos=.ok a.x.at_.toUInt64 := e.arg ptr
        have value : liveAt (e.slots f) j=.ok (a.x.write.item.bucket fields) := e.held entry_
        obtain ⟨lt,hole⟩ := a.x.gap (a.placed.trans yes)
        have fit := a.x.write.prepared.1.cursor_fit a.x.toRequest.key
        change runOp _ (e.slots f) _ _=_
        rw [WordMap.Backing.give cells idx fit lt hole value,Env.put,Env.put];rfl⟩
    else none
  | .stake i pos j =>
    if h : s.placed ∧ f.object? i=some (.atom .written) ∧ f.number? pos=some (.ref .dest) then
      some ⟨true,(f.set! i (atom .resized)).set! j (.object (row .count)),m,fun a => by
        obtain ⟨yes,src,ptr⟩ := h
        let e := world cached s a
        have cells : liveAt (e.slots f) i=.ok (a.x.write.written.backing fields) := e.held src
        have idx : readArg (e.slots f) pos=.ok a.x.at_.toUInt64 := e.arg ptr
        have fit := a.x.write.prepared.1.cursor_fit a.x.toRequest.key
        have placed := a.placed.trans yes
        change runOp _ (e.slots f) _ _=_
        rw [WordMap.Backing.take cells idx fit (a.x.occupied placed),a.x.rollback placed,Env.put,Env.put];rfl⟩
    else none
  | .drop i =>
    if h : f.object? i=some (row .count) then
      some ⟨true,f.set! i .vacant,m,fun a => by
        have held : liveAt ((world cached s a).slots f) i=.ok (a.x.write.item.bucket fields) := (world cached s a).held h
        dsimp only; simp only [runOp,held,Env.put,bind,Except.bind,pure,Except.pure]
        simp [WordMap.Pair.bucket,fields,release,Env.value]⟩
    else structured? (env cached s) (.drop i) f m
  | op => structured? (env cached s) op f m

end Vive.Core.Reference.Library.BytePool.Index.Intern
