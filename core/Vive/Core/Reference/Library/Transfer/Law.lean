-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Transfer.Body
import Vive.Core.Reference.Library.Transfer.Segment
import Vive.Core.Reference.Provider.Attempt
import Vive.Core.Reference.Library.Dialogue.Visible

/-! Exact provider runs of a checked transfer body. The last response
    determines the typed payload for the continuation. The host and
    memory can evolve at every retry. -/
namespace Vive.Core.Reference.Library.Transfer

open Adapter Provider
open Machine (frame)
open Dialogue (visible)
variable {I W V : Type} {e : World I W V} {spec : Spec W V} {oracle : Oracle σ}

def Spec.attempt (sp : Spec W V) (a : Env W V) (service : Oracle σ) :=
  Attempt service sp.retry (.external sp.symbol) (a.slots sp.request) (a.memory sp.atRequest)

def Spec.stutters (sp : Spec W V) (a : Env W V) (service : Oracle σ) :=
  ∀ m h out k, service (.external sp.symbol) (a.slots sp.request) m h out k →
    sp.retry → out.ok = false → out.slots = a.slots sp.request

def Spec.result (sp : Spec W V) (b : Env W V) (ok : Bool) :=
  Machine.Stop.returned (sp.after ok).ok (b.slots (sp.after ok).outputs)

def Body.active (c : Body e p q spec) (x : I) (out : Reference.Effect) :=
  Provider.resume (site e q c.pc c.start.out x) c.args [] c.yes c.no out

def Body.received (c : Body e p q spec) (x : I) (y : I) (out : Reference.Effect) :=
  let b := e y
  b.saved = (e x).slots c.start.out ∧ b.policy = (e x).policy ∧ b.memory 0 = out.mem ∧
    out.slots = b.slots (spec.after out.ok).reply

def Body.replies (c : Body e p q spec) (x : I) (y : Reference.Effect → I) (service : Oracle σ) (h : σ) :=
  ∀ n out k, spec.attempt (e x) service h n out k → c.received x (y out) out

private theorem restore {a : Env W V} {s t : Template W V} :
    restoreArgs (moveArgs (a.slots s) args) args (a.slots t) = a.slots (s.restore args t) :=
  (a.restore_slots s t args fun _ _ => rfl).symm

theorem Body.calls (c : Body e p q spec) (x : I) (stable : spec.stutters (e x) oracle) :
    Execution p (e x).policy oracle (entry e q spec.inputs x) [] ((e x).memory spec.initial) h stop mem k ↔
      ∃ n out mid, spec.attempt (e x) oracle h n out mid ∧
        Execution p (e x).policy oracle (c.active x out) [] out.mem mid stop mem k := by
  have prepared : prepareCall ((e x).slots c.start.out) c.args [] = .ok (some ((e x).slots spec.request,[])) := by
    rw [← c.operands,Env.args]; rfl
  have loop : ∀ m h failed k, oracle (.external spec.symbol) ((e x).slots spec.request) m h failed k →
      spec.retry → failed.ok = false → c.active x failed = site e q c.pc c.start.out x := by
    intro m state failed k sent repeat_ no
    obtain ⟨pc,cells⟩ := c.loop repeat_
    simp [Body.active,Provider.resume,site,no,pc,stable _ _ _ _ sent repeat_ no,restoreParents,restore,cells]
  rw [c.start.runs x,c.memory]
  exact Execution.attempt c.here prepared c.found c.external_ loop

theorem visible_eq (h : Prefix out raw) :
    visible out.size (.returned ok raw) = .returned ok out := by
  change Machine.Stop.returned ok (raw.toList.take out.size).toArray = _
  rw [h]

theorem Body.answer (c : Body e p q spec) (t : spec.attempt (e x) oracle state n out h)
    (given : c.received x y out) :
    ∃ raw, visible q.decl.args.length raw = spec.result (e y) out.ok ∧
      ∀ res mem k, Execution p (e x).policy oracle (c.active x out) [] out.mem h res mem k ↔
        res = raw ∧ mem = (e y).memory (spec.after out.ok).final ∧ k = h := by
  obtain ⟨saved,rule,bank,received⟩ := given
  let b := e y
  have replay : c.active x out =
      site e q (if out.ok then c.yes else c.no) ((retained c.start.out).restore c.args (spec.after out.ok).reply) y := by
    unfold Body.active Provider.resume site
    simp only [restoreParents,List.foldl_nil]
    rw [← restore, retained_eq saved,←received]
  obtain ⟨slots,done,values⟩ := (c.resume_ out.ok t.terminal).runs y
  rw [rule,bank,←replay] at done
  refine ⟨.returned (spec.after out.ok).ok slots, ?_,fun _ _ _ => Execution.ordinary_iff done⟩
  have size : (b.slots (spec.after out.ok).outputs).size = q.decl.args.length := by simp [Env.slots,c.arity]
  rw [← size]
  exact visible_eq values

theorem Body.runs (c : Body e p q spec) (stable : spec.stutters (e x) oracle) (given : c.replies x y oracle h) :
    (∃ raw, Execution p (e x).policy oracle (entry e q spec.inputs x) [] ((e x).memory spec.initial) h raw mem k ∧
      visible q.decl.args.length raw = stop) ↔
    ∃ n out, spec.attempt (e x) oracle h n out k ∧ stop = spec.result (e (y out)) out.ok ∧ mem = (e (y out)).memory (spec.after out.ok).final := by
  constructor
  · rintro ⟨raw,run,rfl⟩
    obtain ⟨n,out,mid,t,rest⟩ := (c.calls x stable).mp run
    obtain ⟨_,vis,concludes⟩ := c.answer t (given _ _ _ t)
    obtain ⟨rfl,rfl,rfl⟩ := (concludes ..).mp rest
    exact ⟨n,out,t,vis,rfl⟩
  · rintro ⟨n,out,t,rfl,rfl⟩
    obtain ⟨raw,vis,concludes⟩ := c.answer t (given _ _ _ t)
    exact ⟨raw,(c.calls x stable).mpr ⟨n,out,k,t,(concludes ..).mpr ⟨rfl,rfl,rfl⟩⟩,vis⟩

end Vive.Core.Reference.Library.Transfer
