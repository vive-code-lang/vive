-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Generation.Expansion

namespace ViveProofs.Effects.Generation

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)

/-- A lexical task scope in the actual declaration of a checked function. -/
def LocalScope (f : CheckedFunction) := ∃ fn, f.decl.value = .function fn ∧ InBody fn.body

/-- The row before specialization and the actual reads which produced and
    emitted it. Solver states can differ between generation and emission. -/
structure Derivation (row : Inferred) (f : CheckedFunction) : Prop where
  shape : row.work.decl.value = .function row.work.function
  infer : ∃ q z, Reads (Elaboration.infer row.work) q row z
  emit : ∃ plan : Instances, ∃ ts q z, Filled row ts (plan.target.getD row.work.decl.name.text {}) ∧
    Reads (plan.emit ts row) q f z

def InferredFrom (f : CheckedFunction) :=
  ∃ w : Work, ∃ row q z, Reads (infer w) q row z ∧
    f.decl = w.decl ∧ f.path = w.path ∧ w.decl.value = .function w.function

structure Seeded (f : CheckedFunction) : Prop where
  derivation : ∃ row, Derivation row f
  function : ∃ fn, f.decl.value = .function fn
  task : "spawn" ∈ f.effects ↔ LocalScope f
  covered : CallsCovered f

private theorem emitted (ok : Reads (Instances.emit plan ts row) q f z) :
    let source := row.specialize ts (plan.target.getD row.work.decl.name.text {})
    Finished source f ∧ (RowCovered source → CallsCovered f) := by
  unfold Instances.emit at ok
  obtain ⟨_,_,read,done_⟩ := (reads_bind ..).mp ok
  cases done_
  obtain ⟨decl,path,calls,effect⟩ := finish_row read
  have complete := finish_covered read
  exact ⟨⟨decl,path,calls,effect⟩,complete⟩

theorem Derivation.effects (h : Derivation row f) : f.effects = if row.task then #["spawn"] else #[] := by
  obtain ⟨_,_,_,_,_,run⟩ := h.emit
  exact (emitted run).1.task

theorem Derivation.inferred (h : Derivation row f) : InferredFrom f := by
  obtain ⟨q,z,body⟩ := h.infer
  obtain ⟨_,_,_,_,_,run⟩ := h.emit
  have fields := (emitted run).1
  exact ⟨row.work,row,q,z,body,fields.decl,fields.path,h.shape⟩

theorem Seeded.inferred (s : Seeded f) : InferredFrom f := by
  obtain ⟨_,h⟩ := s.derivation
  exact h.inferred

theorem emit_seeded (body : Ready row after) (requests : Filled row ts (plan.target.getD row.work.decl.name.text {}))
    (ok : Reads (Instances.emit plan ts row) q f z) : Seeded f := by
  obtain ⟨fields,covered⟩ := emitted ok
  have shape : f.decl.value = .function row.work.function := by rw [fields.decl]; exact body.shape
  have trace : Derivation row f := ⟨body.shape,body.inferred,⟨plan,ts,_,_,requests,ok⟩⟩
  refine ⟨⟨row,trace⟩,⟨_,shape⟩,?_,covered (specialize_covered body.covered requests)⟩
  rw [fields.spawn]
  change row.task = true ↔ _
  simp [LocalScope,shape,body.task]

def input (w : Work) := (w.path,w.decl)
def output (f : CheckedFunction) := (f.path,f.decl)

private theorem emit_location (ok : Reads (Instances.emit plan ts row) q f z) : output f = input row.work := by
  have h := (emitted ok).1
  unfold output
  rw [h.path,h.decl]
  rfl

def InOrder (work : Array Work) (fs : Array CheckedFunction) := work.toList.map input <+: fs.toList.map output

structure Group (work : Array Work) (fs : Array CheckedFunction) : Prop where
  order : InOrder work fs
  seeded : ∀ f ∈ fs, Seeded f

theorem solve_group (ts : q.templates = templates) (shapes : ∀ w ∈ work, w.decl.value = .function w.function)
    (h : Reads (solveGroup units work templates pub) q (functions,names) z) : Group work functions := by
  unfold solveGroup at h
  obtain ⟨_,_,priv,h⟩ := (reads_bind ..).mp h
  obtain ⟨rows,u,inputs,h⟩ := (reads_bind ..).mp h
  obtain ⟨_,_,solved,h⟩ := (reads_bind ..).mp h
  obtain ⟨plan,m,walk,h⟩ := (reads_bind ..).mp h
  obtain ⟨_,_,_,h⟩ := (reads_bind ..).mp h
  obtain ⟨out,_,collect,h⟩ := (reads_bind ..).mp h
  cases h
  have sequence := Sequence.array inputs
  obtain ⟨grew,ready⟩ := infer_all sequence (by simpa using shapes)
  have done_ := (solve_records.success solved).queue
  have filled := expanded (fun row mem => (ready row (Array.mem_toList.mpr mem)).grow done_) walk
  have names : m.templates = templates := by
    rw [filled.queue.templates,done_.templates,grew.templates,((privateInputs_records _).success priv).queue.templates,ts]
  have emit := Sequence.array collect
  constructor
  · have init := sequence.project input (fun row => input row.work) (fun ok => congrArg input (infer_row ok).source)
    have final := emit.project (fun row => input row.work) output (fun ok => emit_location ok)
    unfold InOrder
    rw [←init,final]
    exact filled.retained.map _
  · intro f mem
    obtain ⟨row,orig,_,_,ok⟩ := emit.member (Array.mem_toList.mpr mem)
    have member := Array.mem_toList.mp orig
    have calls := filled.filled member
    rw [names] at calls
    exact emit_seeded (filled.ready row member) calls ok

open Vive.Core.Result (bind_ok)

/-- All authored monomorphic bodies survive in order. Every emitted row,
    including a newly specialized instance, identifies its lexical task
    flag and covers all typed procedure targets in its call list. -/
theorem check_prepared (ok : checkPrepared units env ext pub = .ok out) :
    Group (workList units) out.functions ∧ out.types = (assemble env out.functions).types := by
  unfold checkPrepared at ok
  obtain ⟨ts,_,ok⟩ := bind_ok ok
  obtain ⟨checker,prep,ok⟩ := bind_ok ok
  obtain ⟨⟨⟨fs,instances⟩,z⟩,solved,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  have group := solve_group (prepared prep) (fun w h => ((work_iff units w).mp h).function)
    (ViveProofs.Parser.finish_iff.mp solved)
  cases Except.ok.inj ok
  exact ⟨group,rfl⟩

theorem InOrder.authored (h : InOrder (workList units) fs) (origin : Authored units w) :
    ∃ f ∈ fs, f.path = w.path ∧ f.decl = w.decl := by
  have mem := (work_iff units w).mpr origin
  have present : input w ∈ (workList units).toList.map input := List.mem_map.mpr ⟨w,Array.mem_toList.mpr mem,rfl⟩
  obtain ⟨f,found,eq⟩ := List.mem_map.mp (h.subset present)
  exact ⟨f,Array.mem_toList.mp found,Prod.mk.inj eq⟩

theorem Group.authored (h : Group (workList units) fs) (origin : Authored units w) :
    ∃ f ∈ fs, f.path = w.path ∧ f.decl = w.decl := h.order.authored origin

end ViveProofs.Effects.Generation
