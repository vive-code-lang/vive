-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Views.Snapshots
import ViveProofs.Renderer.Views.ABI.Inputs
import ViveProofs.Renderer.Views.Packed.Host
import ViveProofs.Renderer.Views.Artifact
import ViveProofs.Renderer.Views.ABI

namespace ViveProofs.Renderer.Views.Snapshots
open Vive Vive.Core
open C.Views.Snapshots (Adapter)
open Compiler.Rendered.Views.Snapshots (Signature aggregateType Header Entry spans)
open C.Views (Helpers Mode Heap)
open ABI (Caller)
open Reference
open Renderer.Optimization (Completed)
open Reference.FrameOccupancy.Composition (layout)

/-- The worker returns one private aggregate. Its byte operands use
    the same range policy as a call that returns its value directly. -/
def frame (a : Adapter) : C.Views.Public.Wrapper :=
  { name := a.name, target := a.target, inputs := a.inputs, outputs := [.aggregate]
    resultType := some a.alias, tests := [], grouped := none, status := a.status, strict := false }

theorem signature (form : Signature records q a) : ABI.SignatureOf q (frame a) (aggregateType records) :=
  ABI.signatureOf form.1

theorem designated (form : Signature records q a) :
    ∃ dst, q.args[a.inputs.length]? = some dst ∧ !dst.live ∧ q.liveOnExit true dst ∧
      ((∃ ts, layout records dst.ty = .product ts) ∨ (∃ ts, layout records dst.ty = .choice ts)) := by
  obtain ⟨slot,at_,off,shaped,live⟩ := (signature form).output 0 (by simp [frame])
  refine ⟨slot,by simpa [frame] using at_,by simp [off],live,?_⟩
  unfold aggregateType at shaped
  split at shaped <;> first | exact .inl ⟨_,by assumption⟩ | exact .inr ⟨_,by assumption⟩ | simp at shaped

theorem inputs (form : Signature records q a) :
    ∀ r ∈ q.args.zipIdx, r.1.live → r.2 < a.inputs.length := by
  rintro ⟨s,i⟩ at_ live
  have hit := List.mem_zipIdx_iff_getElem?.mp at_
  have inside := (List.getElem?_eq_some_iff.mp hit).1
  have width : q.args.length = a.inputs.length+1 := (signature form).arity
  by_cases eq : i = a.inputs.length
  · obtain ⟨slot,found,empty,_⟩ := designated form
    subst i
    cases Option.some.inj (found.symm.trans hit)
    change s.live = true at live
    simp [live] at empty
  · exact (show i < a.inputs.length by omega)


def addresses (h : Caller) (size : UInt64) : C.Views.Addresses :=
  let a := h.addresses
  ⟨fun i => if i = h.inputs.length then a.result 0 else a.base i,
   fun i => if i = h.inputs.length then size else a.size i,a.result⟩

def preflight (s : Adapter) (rt : Helpers) (h : Caller) (size : UInt64) :=
  C.Views.passed (addresses h size) s.tests rt && h.inBounds s.bounds

def Admitted (d : Proc) (s : Adapter) (h : Caller) (size : UInt64) :=
  C.Views.Admitted (addresses h size) (spans s) ∧ h.domains d

theorem admits {q : Proc} (s : Adapter) (h : Caller)
    (layout : ∀ r ∈ q.args.zipIdx, r.1.live → r.2 < s.inputs.length)
    (length : h.inputs.length = s.inputs.length)
    (same : s.bounds = Native.ObjectC.inputBounds q) (ranges : C.Views.Covers (spans s) s.tests)
    (rt : Helpers.Linked helpers) :
    preflight s helpers h size ↔ Admitted q s h size := by
  rw [preflight,Bool.and_eq_true,ranges.linked rt,same,Admitted]
  exact and_congr_right fun _ => ABI.boundsAgree h q (by simpa only [length] using layout)


private theorem operandRanges (s : Adapter) (h : Caller) (size : UInt64)
    (length : h.inputs.length = s.inputs.length)
    (ad : C.Views.Admitted (addresses h size) (spans s)) : C.Views.Admitted h.addresses (frame s).regions := by
  let rs := C.Views.regions (s.inputs.map Mode.kind) 0
  change C.Views.Admitted h.addresses rs
  have inside : rs ⊆ spans s := fun _ use => List.mem_append_left _ use
  have same : ∀ v ∈ rs, v.range h.addresses = v.range (addresses h size) := by
    intro v use
    simp only [rs,C.Views.regions,List.range_zero,List.map_nil,List.append_nil] at use
    obtain ⟨⟨k,i⟩,pos,kind⟩ := List.mem_filterMap.mp use
    have at_ := List.mem_zipIdx_iff_getElem?.mp pos
    have small : i < s.inputs.length := by simpa using (List.getElem?_eq_some_iff.mp at_).1
    have other : i ≠ h.inputs.length := by omega
    cases k <;> try contradiction
    cases kind
    simp [C.Views.Region.range,addresses,other]
  constructor
  · intro v use
    rw [same v use]
    exact ad.fits v (inside use)
  · intro v left u right diff edit
    unfold C.Views.Region.apart
    rw [same v left,same u right]
    exact ad.separate v (inside left) u (inside right) diff edit

theorem supplied (e : Entry source root symbol product) (args : ABI.Operands (frame e.adapter) h m)
    (ok : Admitted e.proc.decl e.adapter h size) : e.body.Entry m (h.logical 1) (h.actuals 1) := by
  have ad := operandRanges e.adapter h size args.size ok.1
  have modes : e.body.image.definition.worker.params.map C.Views.Variable.mode = (frame e.adapter).modes := by
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp e.actuals).1
  have selected : e.proc = e.body.original := Option.some.inj (e.selected.symm.trans e.body.selected)
  have original : Signature source.records e.body.original.decl e.adapter := selected ▸ e.original
  exact args.body ad e.body (signature original) (signature e.worker) modes

structure Cell where
  fields : List C.Views.Field
  ready : UInt8
  deriving Repr,DecidableEq

inductive Response where
  | undefined
  | running
  | returned (ok : Bool) (result : Option Cell) (heap : Heap)

def finish (a : Adapter) (old : Option Cell) : C.Views.Status → Response
  | .undefined => .undefined
  | .running _ => .running
  | .returned ok cells heap =>
    if a.status.accepts (if ok then 1 else 0) then
      match cells[a.inputs.length]? with
      | some (some (.aggregate xs)) => .returned true (some ⟨xs,1⟩) heap
      | _ => .undefined
    else .returned false old heap

def call (u : C.Export) (helpers : Helpers) (size : UInt64) (fuel : Nat) (h : Caller)
    (old : Option Cell) (heap : Heap) (host : C.ByteIO.Host := C.Views.Packed.portable) : Response :=
  match u.unit.definitions.getLast?.bind C.Views.Snapshots.parse with
  | none => .undefined
  | some s =>
    if preflight s helpers h size then
      finish s old (C.Views.Program.invoke u.unit.definitions s.target fuel (h.actuals 1) heap host)
    else .returned false old heap

theorem linked (host : C.ByteIO.Host) :
    call u helpers size fuel h old heap host = call u helpers size fuel h old heap := by
  simp only [call,C.Views.Program.invoke,C.Views.Program.launch,Packed.execute host]

def Effect (s : Adapter) (old : Option Cell) (obs : Renderer.Optimization.Observation) (ok : Bool) (out : Option Cell) :=
  ∃ raw, obs = some (ok,raw) ∧
    if ok then ∃ xs, raw[s.inputs.length]? = some (some (.record (xs.map fieldValue))) ∧ out = some ⟨xs,1⟩
    else out = old

private theorem fieldsEq (xs : List C.Views.Field) : ∀ ys, xs.map fieldValue = ys.map fieldValue → xs = ys := by
  induction xs using C.Views.Field.rec_1
    (motive_1 := fun x => ∀ y, fieldValue x = fieldValue y → x = y)
  case word _ y h => cases y <;> simp_all [fieldValue]
  case fields xs ih y h =>
    cases y with
    | word _ => simp [fieldValue] at h
    | fields ys => exact congrArg C.Views.Field.fields (ih ys (by simpa [fieldValue] using h))
  case nil => intro ys; cases ys <;> simp
  case cons _ _ ih ihs =>
    rintro (_|⟨y,ys⟩) h
    · contradiction
    · rw [ih _ (List.cons.inj h).1, ihs _ (List.cons.inj h).2]

/-- An observation determines the exact status and active fields. -/
theorem Effect.unique (a : Effect s old obs b out) (a' : Effect s old obs b' out') :
    b = b' ∧ out = out' := by
  obtain ⟨_,seen,stored⟩ := a
  obtain ⟨_,got,placed⟩ := a'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (seen.symm.trans got))
  refine ⟨rfl,?_⟩
  cases b
  · exact stored.trans placed.symm
  · obtain ⟨xs,left,rfl⟩ := stored
    obtain ⟨ys,right,rfl⟩ := placed
    have eq := Reference.Value.record.inj (Option.some.inj (Option.some.inj (left.symm.trans right)))
    rw [fieldsEq _ _ eq]

private theorem observed (body : WorkerReceipt g q vars true c (some (true,raw)) m)
    (form : Signature g.records q.decl a) :
    ∃ xs, raw[a.inputs.length]? = some (some (.record (xs.map fieldValue))) ∧
      c[a.inputs.length]? = some (some (.aggregate xs)) := by
  obtain ⟨dst,hit,_,live,layout_⟩ := designated form
  obtain ⟨slots,seen,typed,holds⟩ := body
  have need := typed a.inputs.length dst hit
  rw [live] at need
  cases eq : slots[a.inputs.length]! with
  | none => simpa [eq] using need.present
  | some v =>
    have shaped := need.typed v eq
    have record_ : ∃ fs, v = .record fs := by
      rcases layout_ with ⟨ts,form_⟩ | ⟨ts,form_⟩ <;> rw [form_] at shaped <;> cases shaped <;> exact ⟨_,rfl⟩
    obtain ⟨fs,rfl⟩ := record_
    have present : slots[a.inputs.length]? = some (some (.record fs)) := by
      simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at eq
      cases at_ : slots[a.inputs.length]? <;> simp [at_] at eq
      rw [eq]
    have inside := (List.getElem?_eq_some_iff.mp hit).1
    obtain ⟨_,out,link⟩ := holds.has present (.inl inside)
    cases link
    refine ⟨_,?_,out⟩
    rw [←(Prod.mk.inj (Option.some.inj seen)).2]
    simp [inside,eq]

private theorem released (body : WorkerReceipt g q vars ok c obs m) (form : Signature g.records q.decl a) :
    ∃ out, finish a old (.returned ok c heap) = .returned ok out heap ∧ Effect a old obs ok out := by
  have value : ∃ raw, obs = some (ok,raw) := by
    obtain ⟨_,eq,_⟩ := body
    exact ⟨_,eq.symm⟩
  obtain ⟨raw,rfl⟩ := value
  simp only [finish,C.Scalar.StatusTest.boolean]
  cases ok with
  | false => exact ⟨old,rfl,raw,rfl,rfl⟩
  | true =>
    obtain ⟨xs,seen,got⟩ := observed body form
    exact ⟨some ⟨xs,1⟩,by simp [got],raw,rfl,xs,seen,rfl⟩

variable {h : Caller}

theorem rejected (e : Header source root symbol product) (length : h.inputs.length = e.adapter.inputs.length)
    (rt : Helpers.Linked helpers) (bad : ¬ Admitted e.proc.decl e.adapter h size) :
    call product helpers size fuel h old heap = .returned false old heap := by
  have no := mt (admits e.adapter h (inputs e.original) length e.bounds e.covers rt).mp bad
  simp [call,e.read,no]

variable (e : Entry source root symbol product) (length : h.inputs.length = e.adapter.inputs.length)
  (rt : Helpers.Linked helpers)
include length rt

variable (ok : Admitted e.proc.decl e.adapter h size)
include ok

private theorem entered :
    call product helpers size fuel h old heap =
      finish e.adapter old (C.Views.Program.invoke product.unit.definitions e.adapter.target fuel (h.actuals 1) heap) := by
  have yes := (admits e.adapter h (inputs e.original) length e.bounds e.covers rt).mpr ok
  simp [call,e.read,yes]

variable (args : ABI.Operands (frame e.adapter) h m)
include args

theorem source_to_c (done : Completed source e.body.original policy (h.logical 1) m obs final) :
    ∃ fuel b out, call product helpers size fuel h old m.regions = .returned b out final.regions ∧
      Effect e.adapter old obs b out ∧ Interleaving.Confined (footprint e.body.image.definition.worker.params (h.actuals 1)) m final := by
  obtain ⟨fuel,b,c,ran,body,changes⟩ := e.body.source_to_c (supplied e args ok) done
  obtain ⟨out,stop,effect⟩ := released (old := old) (heap := final.regions) body e.worker
  exact ⟨fuel,b,out,by rw [entered e length rt ok,ran,stop],effect,changes⟩

theorem c_to_source (policy : RunPolicy)
    (run_ : call product helpers size fuel h old m.regions = .returned b out heap) :
    ∃ obs final, Completed source e.body.original policy (h.logical 1) m obs final ∧ heap = final.regions ∧
      Effect e.adapter old obs b out ∧ Interleaving.Confined (footprint e.body.image.definition.worker.params (h.actuals 1)) m final := by
  rw [entered e length rt ok] at run_
  cases ran : C.Views.Program.invoke product.unit.definitions e.adapter.target fuel (h.actuals 1) m.regions <;>
    rw [ran] at run_ <;> try contradiction
  obtain ⟨obs,final,src,rfl,body,changes⟩ := e.body.c_to_source (supplied e args ok) policy ran
  obtain ⟨_,stop,effect⟩ := released (old := old) (heap := final.regions) body e.worker
  cases stop.symm.trans run_
  exact ⟨obs,final,src,rfl,effect,changes⟩

/-- A matching completion determines the modeled C reply and byte heap. -/
theorem source_iff (policy : RunPolicy) :
    (∃ fuel, call product helpers size fuel h old m.regions = .returned b out heap) ↔
      ∃ obs final, Completed source e.body.original policy (h.logical 1) m obs final ∧ heap = final.regions ∧
        Effect e.adapter old obs b out ∧
        Interleaving.Confined (footprint e.body.image.definition.worker.params (h.actuals 1)) m final := by
  constructor
  · rintro ⟨_,ran⟩
    exact c_to_source e length rt ok args policy ran
  · rintro ⟨_,_,done,rfl,effect,_⟩
    obtain ⟨fuel,_,_,ran,other,_⟩ := source_to_c (old := old) e length rt ok args done
    obtain ⟨rfl,rfl⟩ := effect.unique other
    exact ⟨fuel,ran⟩

theorem defined : call product helpers size fuel h old m.regions ≠ .undefined := by
  let policy : RunPolicy := {}
  rw [entered e length rt ok]
  cases ran : C.Views.Program.invoke product.unit.definitions e.adapter.target fuel (h.actuals 1) m.regions with
  | running _ => simp [finish]
  | undefined => exact (e.body.defined (supplied e args ok) policy fuel ran).elim
  | returned _ _ _ =>
    obtain ⟨_,final,_,rfl,body,_⟩ := e.body.c_to_source (supplied e args ok) policy ran
    obtain ⟨_,stop,_⟩ := released (old := old) (heap := final.regions) body e.worker
    rw [stop]
    simp

end ViveProofs.Renderer.Views.Snapshots
