-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Tuple.Arguments
import ViveProofs.Renderer.Groups.Unit
import ViveProofs.Renderer.Shared.Tuple
import Vive.Core.Reference.Library.Execution

/-!
# Complete worker and host execution

The public adapter and its called worker are parsed from the same
translation unit. A success supplies every fresh slot. The wrapper
publishes its contents, in order, to the struct result or the caller
objects. A refusal keeps every caller cell and zeroes struct fields.
Each C block consumes one or two Reference instructions according to
the validated worker mode.
-/
namespace ViveProofs.ABI.Tuple
open Vive.C.Scalar
open Vive.Core Reference Reference.Machine
open Vive.Compiler.ValueABI (entryArgs)
open Vive.Compiler.ValueABI.Rendered (Body)
open Renderer.Workers
open Renderer.Groups (represent parameter)

def word (slots : Slots) (i : Nat) := (slots[i]?.join.bind raw).getD 0

def Complete (n k : Nat) (slots : Slots) := ∀ i < k,
  slots[n+i]? = some (some (.word (word slots (n+i))))

def values (n k : Nat) (slots : Slots) : List Int :=
  (List.range k).map (fun i => (word slots (n+i)).toNat)

def declined (byValue : Bool) (k : Nat) (caller : Store) : TupleResult :=
  .returned false (if byValue then some (List.replicate k 0) else none) caller

inductive Behavior (byValue : Bool) (dst : Destinations) (caller : Store) (n k : Nat) (m : Memory)
    (source : Result (Stop × Memory)) : TupleResult → Prop where
  | running (fuel : source = .error "value execution exhausted its instruction fuel") :
      Behavior byValue dst caller n k m source (.running state)
  | refused (failure : source = .ok (.returned false slots,m)) :
      Behavior byValue dst caller n k m source (declined byValue k caller)
  | returned (success : source = .ok (.returned true slots,m)) (complete : Complete n k slots)
      (copied : Delivered byValue dst (values n k slots) caller result) :
      Behavior byValue dst caller n k m source result

theorem results_as (pub_ : Image text symbol byValue n k tests) (body : Body pub_.adapter n k graph root unit mode family vacantOnRefusal)
    (out : SuppliedExit body.image.proc true slots)
    (live : Aligned body.image.definition.worker body.image.definition.worker.address work projected)
    (equal : ∀ i < body.image.proc.decl.args.length, projected[i]? = slots[i]?) :
    Complete n k slots ∧ ∀ i < k, TupleAdapter.read work (n+i) = some ((word slots (n+i)).toNat : Int) := by
  have one (i : Nat) (inside : i < k) :
      slots[n+i]? = some (some (.word (word slots (n+i)))) ∧
        TupleAdapter.read work (n+i) = some ((word slots (n+i)).toNat : Int) := by
    have hi : n+i < n+k := by omega
    obtain ⟨v,found,ty⟩ := param_type pub_.shape body hi
    have upper : n+i < body.image.proc.decl.args.length := by rwa [body.frame.1]
    let formal := body.image.proc.decl.args[n+i]
    have declared : body.image.proc.decl.args[n+i]? = some formal := getElem?_pos ..
    have role := body.frame.2 (formal,n+i) (List.mem_zipIdx_iff_getElem?.mpr declared)
    obtain ⟨u,held⟩ := out _ _ declared (role.2.2.2 (by omega)).1
    have same := (equal _ upper).trans held
    obtain ⟨x,cell,fit,payload⟩ := live.readParam (indexed body.image) found same
    rw [ty] at cell fit payload
    rw [payload.2 (by decide)] at held
    have data : word slots (n+i) = intWord x := by simp [word,held,raw]
    exact ⟨by rw [data,held],by simp [TupleAdapter.read,cell,guard,data,decoded x fit,Renderer.convert_id fit]⟩
  exact ⟨fun i h => (one i h).1,fun i h => (one i h).2⟩

theorem publish_as (pub_ : Image text symbol byValue n k tests) (body : Body pub_.adapter n k graph root unit mode family vacantOnRefusal)
    (objects : Objects pub_.adapter dst caller) (ranges : DestinationsOK pub_.adapter dst)
    (out : SuppliedExit body.image.proc true slots)
    (live : Aligned body.image.definition.worker body.image.definition.worker.address work projected)
    (equal : ∀ i < body.image.proc.decl.args.length, projected[i]? = slots[i]?) :
    Complete n k slots ∧ Delivered byValue dst (values n k slots) caller (pub_.adapter.finish dst caller (.returned true work)) := by
  obtain ⟨all,read⟩ := results_as pub_ body out live equal
  have h := delivered pub_.adapter objects ranges (work := work) (fun i => (word slots (n+i)).toNat)
    (by simpa only [pub_.shape.outputs, Shape.arity pub_.shape] using read)
  rw [pub_.shape.resultStyle,pub_.shape.outputs] at h
  exact ⟨all,h⟩

variable (pub_ : Image text symbol byValue n k tests) (body : Body pub_.adapter n k graph root unit mode)
include body pub_

private theorem finish (objects : Objects pub_.adapter dst caller) (ranges : DestinationsOK pub_.adapter dst)
    (agree : AgreementFor (represent body.image.certificate)
      body.image.definition.worker body.image.definition.worker.address m source status)
    (produces : Publishes body.image.proc source) :
    Behavior byValue dst caller n k m source (pub_.adapter.finish dst caller status) := by
  cases status with
  | undefined => exact agree.elim
  | running state => exact .running agree
  | returned ok work =>
    obtain ⟨slots,ran,live⟩ := agree
    cases ok with
    | false =>
      rw [TupleAdapter.finish,Shape.refused pub_.shape]
      exact .refused ran
    | true =>
      obtain ⟨all,sent⟩ := publish_as pub_ body objects ranges (produces _ _ _ ran) live
        (fun _ h => parameter body.image.certificate h)
      exact .returned ran all sent

private theorem worker_run (w : Vive.Compiler.ValueABI.Words) (fuel : Nat) :
    let worker := body.image.definition.worker
    let start := worker.storage (args w n)
    ∃ i, fuel ≤ i ∧ i ≤ fuel*mode.width ∧
    let ref := exec graph policy i (frame body.image.proc (entryArgs n (n+k) w)) [] m
    AgreementFor (represent body.image.certificate) worker worker.address m ref
      (Program.inUnit unit.definitions worker fuel start) ∧
      Publishes body.image.proc ref := by
  obtain ⟨_,typed⟩ := body.typed
  exact Renderer.Groups.unit_within mode body.image typed (initialized body w) (aligned pub_.shape body w) fuel

/-- Whenever the wrapper admits its inputs and destinations, the two
emitted definitions agree with Reference for every worker budget. -/
theorem behavior_within (raw : admitted (pub_.adapter.lookup (args w n)) pub_.adapter.checks = some true)
    (objects : Objects pub_.adapter dst caller) (ranges : DestinationsOK pub_.adapter dst) (fuel : Nat) :
    ∃ i, fuel ≤ i ∧ i ≤ fuel*mode.width ∧ Behavior byValue dst caller n k m (exec graph policy i (frame body.image.proc (entryArgs n (n+k) w)) [] m)
      (runTuple text body.image.definition.text (args w n) dst caller fuel unit.definitions) := by
  have pass := (range_decision _ pub_.shape.ranges).mpr ranges
  obtain ⟨i,lo,hi,step,produces⟩ := worker_run (policy := policy) (m := m) pub_ body w fuel
  simp only [runTuple,pub_.parsed,body.image.definition.parsed,TupleAdapter.invoke,TupleAdapter.start,
    if_pos body.called,raw,if_pos pass,Renderer.Shared.Tuple.work_eq body.called]
  exact ⟨i,lo,hi,finish pub_ body objects ranges step produces⟩

/-- On an ordinary worker refusal the caller storage and any struct
payload follow the failure convention even when the outputs lack values. -/
theorem refusal (raw : admitted (pub_.adapter.lookup (args w n)) pub_.adapter.checks = some true)
    (ref : exec graph policy fuel (frame body.image.proc (entryArgs n (n+k) w)) [] m = .ok (.returned false slots,m)) :
    runTuple text body.image.definition.text (args w n) dst caller fuel unit.definitions = declined byValue k caller := by
  obtain ⟨i,lo,_,step,_⟩ := worker_run (policy := policy) (m := m) pub_ body w fuel
  rw [Library.more ref lo] at step
  simp only [runTuple,pub_.parsed,body.image.definition.parsed,TupleAdapter.invoke,TupleAdapter.start,
    if_pos body.called,raw,Renderer.Shared.Tuple.work_eq body.called]
  by_cases allow : pub_.adapter.ranges.all (·.passes dst) = true <;> simp only [allow,Bool.false_eq_true,↓reduceIte,Renderer.Shared.Tuple.work_eq body.called]
  · generalize Program.inUnit _ _ _ _ = status at *
    cases status with
    | undefined => exact step.elim
    | running => cases step
    | returned b work =>
      obtain ⟨_,same,_⟩ := step
      cases same
      exact Shape.refused pub_.shape
  · exact Shape.refused pub_.shape

omit body in
theorem behavior (body : Body pub_.adapter n k graph root unit)
    (raw : admitted (pub_.adapter.lookup (args w n)) pub_.adapter.checks = some true)
    (objects : Objects pub_.adapter dst caller) (ranges : DestinationsOK pub_.adapter dst) (fuel : Nat) :
    Behavior byValue dst caller n k m (exec graph policy fuel (frame body.image.proc (entryArgs n (n+k) w)) [] m)
      (runTuple text body.image.definition.text (args w n) dst caller fuel unit.definitions) := by
  obtain ⟨i,lo,hi,proof⟩ := behavior_within (policy := policy) (m := m) pub_ body raw objects ranges fuel
  have same : i = fuel := by simp only [Vive.Compiler.Rendered.Groups.Mode.width] at hi; omega
  rwa [same] at proof

end ViveProofs.ABI.Tuple
