-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CopyBytes.Access
import ViveProofs.Arithmetic.Ambient.Region.Ordered.Frames

/-!
The reference postlude branches on its actual row counter. One successful numerical reply updates the first field before its temporaries are dropped.
-/

namespace ViveProofs.Arithmetic.Ambient.Region.Ordered

open Vive Core Reference
open Reference.Ambient.Region (Input Plan Point Atom PortKind Rule Lane)
open Reference.Ambient.Region.Matrix (Map)
open Reference.Ambient.Region.Ordered (Code Tail Ready head term operation write fold)
open IEEE.Ambient (bits wordBits)
open Matrix (SameArgs reply)
variable {t : Tail} {d : Map} {p : Checked} {q : CheckedProc} {x : Input} {i : UInt64} {s : Slots}
variable {policy : RunPolicy} {oracle : Provider.Oracle σ} {host : IEEE.Ambient.Formula.Host σ}
variable (code : Code t d p q)

theorem branch (h : State (t.point d x i) q s (t.start d)) :
    Sees p policy oracle q code.begin_ s x.mem st res mem last ↔
      Sees p policy oracle q (if i < x.words 2 then code.yes else code.no) s x.mem st res mem last := by
  have lhs : s[t.cursor]? = some (some (.word i)) := h.known (t.cursor,.index) (.head _)
  have step : Machine.advance p policy ⟨q,code.begin_,s⟩ [] x.mem =
      .ok (.next ⟨q,if i < x.words 2 then code.yes else code.no,s⟩ [] x.mem) := by
    simp [Machine.advance,code.test,Plan.test,Tail.plan,runOp,word lhs,word (limit code h),
      IR.Cmp.eval,bind,Except.bind,pure,Except.pure]
  exact same (fun _ _ _ _ => Provider.Execution.after step)

theorem finish (h : State (t.point d x i) q s (t.start d)) :
    Sees p policy oracle q code.no s x.mem st res mem last ↔
      res = .returned true (Matrix.reply d x) ∧ mem = x.mem ∧ last = st := by
  obtain ⟨s',final,path⟩ := walk (p := p) (policy := policy) (oracle := oracle) code.result (by simp [Safe,Rule.ready]) h
  have ret : Machine.advance p policy ⟨q,code.end_,s'⟩ [] x.mem = .ok (.stop (.returned true s') x.mem) := by
    simp [Machine.advance,code.finish,pure,Except.pure]
  have done_ : s'.extract 0 q.decl.args.length = Matrix.reply d x := by
    have proof : Reference.Ambient.Region.Holds (t.point d x i) s' ((t.plan d).ports.put (4,.word 2)) := final.known
    have end_ := placement proof
    rw [←arity code.rows.aligned,Matrix.reply,arguments t d x]
    exact end_
  change Same p policy oracle q x.mem _ _ _ _ at path
  rw [same path]
  unfold Sees At
  simp only [Provider.Execution.after ret,Provider.After,visible]
  constructor
  · rintro ⟨_,⟨rfl,rfl,rfl⟩,rfl⟩; exact ⟨congrArg _ done_,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨_,⟨rfl,rfl,rfl⟩,congrArg _ done_⟩

theorem stored (v : IEEE.Raw d.inner.p) (from_ : State (answered (t.point d x i) v) q s (t.values d))
    (ok : Ready t d x) (enter : i < x.words 2) :
    ∃ s', State (t.point d {x with mem:=write d x v} (i+1)) q s' (t.start d) ∧
      (Sees p policy oracle q code.call.cont s x.mem st res mem last ↔
        Sees p policy oracle q code.begin_ s' (write d x v) st res mem last) := by
  obtain ⟨a,ready,path⟩ := walk (p := p) (policy := policy) (oracle := oracle) code.wire (by simp [Safe,Rule.ready]) from_
  have kept : State (answered (t.point d x i) v) q a (t.values d) :=
    ⟨ready.size,fun _ h => ready.known _ (.tail _ h)⟩
  have view : readByteView a 1 = .ok (x.views 1) := byteView (destination code kept)
  have data : readArg a (.reg t.output) = .ok (wordBits v) := word (ready.known (t.output,.carrier) (.head _))
  have first : readArg a (.lit 0) = .ok 0 := rfl
  have enough : (0:UInt64).toNat + d.layout.bytes ≤ (x.views 1).length := by
    have b := (ok.source.store i enter).1
    simp;omega
  have op := RepeatedStores.run_store_field (m := x.mem) (policy := policy) view first data enough (ok.source.width v) (ok.source.store i enter).2.1
  have run : Machine.advance p policy ⟨q,code.save,a⟩ [] x.mem = .ok (.next ⟨q,code.resume,a⟩ [] (write d x v)) := by
    simp [Machine.advance,code.output,Tail.store,op,write,bind,Except.bind,pure,Except.pure]
  obtain ⟨b,reenter,again⟩ := walkWith (m := write d x v) (p := p) (policy := policy) (oracle := oracle)
    (by simp [Synchronized,Tail.drop,Rule.accesses]) code.next (by simp [Safe,Tail.drop,Rule.ready]) kept
  refine ⟨b,advance_state v _ reenter,?_⟩
  change Same p policy oracle q x.mem _ _ _ _ at path
  rw [same path,←same again]
  unfold Sees At
  simp only [Provider.Execution.after run,Provider.After]

end ViveProofs.Arithmetic.Ambient.Region.Ordered
