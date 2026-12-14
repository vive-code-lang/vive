-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Prefix.Passage

/-! The scalar labels reach the store with exactly the modular
    carry. Count both arms of a zero-cursor choice separately. -/
namespace ViveProofs.Renderer.Views.Prefix
open Vive C.Views C.Views.Prefix
open C.Views.Lanes (word number)
open Paint (slot)
variable {w : Worker} {p : Plan} {a : Shape w p} {s : Slots} {d : Descriptor} {hi i z : UInt64} {m out : Heap}
variable (h : At a s d hi i z) (b : UInt8)
include h

theorem At.fork (fork : p.start ≠ .carry) :
    ScalarTrace w 1 ⟨a.take.success,sampled a s b,m⟩
      (.running ⟨if i = 0 then a.branch.special else a.branch.regular,sampled a s b,m⟩) := by
  have f := a.fork
  simp only [Branch.fork,if_neg fork] at f
  rcases f.1 with right | left
  · have eq := test_eq (h.read b.toUInt64).index (eval_literal (word_range 0))
    exact ScalarTrace.one right rfl (by simp [Block.eval,Plan.zero,eq])
  · have eq := test_eq (eval_literal (word_range 0)) (h.read b.toUInt64).index
    exact ScalarTrace.one left rfl (by simp [Block.eval,Plan.zeroLeft,eq,eq_comm])

private theorem At.compute :
    ScalarTrace w 2 ⟨a.branch.regular,sampled a s b,m⟩
      (.running ⟨a.branch.join_,slot (combined a s z b) a.fields.state (byte (p.eval z b.toUInt64)),m⟩) :=
  (ScalarTrace.one a.reduce rfl (h.combine b)).then_ (ScalarTrace.one a.mask rfl (h.mask b))

theorem At.middle :
    ScalarTrace w (p.cost w i-6) ⟨a.take.success,sampled a s b,m⟩ (.running ⟨a.finish,kept a s i z b,m⟩) := by
  have f := a.fork
  by_cases pre : p.start = .carry
  · simp only [Branch.fork,if_pos pre] at f
    simpa [kept,reset,update,Plan.cost,pre,f.1,f.2] using h.compute b (m:=m)
  · simp only [Branch.fork,if_neg pre] at f
    have branch := h.fork b pre (m:=m)
    have first_ := ScalarTrace.one (m:=m) f.2.1 rfl (h.first b)
    have other := h.compute b (m:=m)
    have order : p.firstJumps w = (a.branch.join_ == a.finish) := by simp [Plan.firstJumps,a.proposed]
    by_cases direct : a.branch.join_ = a.finish
    · rw [if_pos direct] at f
      rw [direct] at other
      by_cases zero : i = 0
      · rw [if_pos zero] at branch
        simpa [kept,reset,update,Plan.cost,pre,order,direct,zero,truncate] using (branch.then_ first_).then_ (jump f.2.2)
      · rw [if_neg zero] at branch
        simpa [kept,reset,update,Plan.cost,pre,order,direct,zero] using branch.then_ other
    · rw [if_neg direct] at f
      rw [f.2.2.1] at first_
      by_cases zero : i = 0
      · rw [if_pos zero] at branch
        simpa [kept,reset,update,Plan.cost,pre,order,direct,zero,truncate] using branch.then_ first_
      · rw [if_neg zero] at branch
        simpa [kept,reset,update,Plan.cost,pre,order,direct,zero] using (branch.then_ other).then_ (jump f.2.2.2)

def advance (a : Shape w p) (s : Slots) (i z : UInt64) (x : UInt8) :=
  slot (kept a s i z x) a.fields.cursor (i+1)

theorem At.lap (lt : i < hi) (fit : i < d.len) (load : d.load? m i = some b)
    (store : d.store? m i (update p (i==0) z b.toUInt64).toUInt8 = some out) :
    ScalarTrace w (p.cost w i) ⟨p.fallback,s,m⟩ (.running ⟨p.fallback,advance a s i z b,out⟩) := by
  have arg (plain : p.start = .carry) :
      value (lookup w.vars (kept a s i z b)) (p.masked a.tmp) = some (update p (i==0) z b.toUInt64) := by
    have hit : readWord (kept a s i z b) a.fields.work = some (part p z b) := by
      simp [kept,reset,plain,combined,sampled,slot,readWord,h.work,(distinct a).2.2.2.2.1.symm]
    simpa [update,plain] using masked b hit
  have trace := ((h.load lt b load (.inr fit)).then_ (h.middle b)).then_ ((h.accept b).store arg store)
  have n : 3 + (p.cost w i - 6 + 3) = p.cost w i := by unfold Plan.cost; repeat' first | rfl | split | dsimp only
  rw [n] at trace
  exact trace

theorem At.step : At a (advance a s i z b) d hi (i+1) (update p (i==0) z b.toUInt64) :=
  (h.accept b).next _

end ViveProofs.Renderer.Views.Prefix
