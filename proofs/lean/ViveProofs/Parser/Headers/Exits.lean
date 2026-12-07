-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical
import ViveProofs.Parser.Headers.Source
import ViveProofs.CoreSyntax.Types.Declaration

/-! Exit elaboration records both result lists and the cleanup of
    precisely the consumed places absent from the chosen completion. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface.Frame (LogicalExits)
open Vive.Surface.Frame.Logical (Header Parameter InputOpening)
open Vive.Source (ArithmeticMode)
open Declarations (except_bind_ok)

def FloatParameter (name : String) (param : Option String) :=
  if name.contains ':' then ∃ d, CoreSyntax.Types.Declaration name d ∧ (if d.floatFamily then d.params.head? else none) = param
  else none = param

def release (h : Header) (returned : List String) :=
  ((h.inputs.filter (·.mode == "take")).filter (fun p => !returned.contains p.name)).map Parameter.name

def completion (h : Header) (defaultMode : ArithmeticMode) (qualifier : String) (floatParam : Option String) : LogicalExits :=
  let success := h.outputs.map Parameter.name
  { qualifier, floatParam, arithmetic := h.declaration.wordArithmetic.getD defaultMode,
    success, resultDefaults := h.outputs.filterMap (·.defaultValue?), failure := h.failure, clearSuccess := release h success, clearFailure := release h h.failure,
    openings := h.inputs.flatMap fun x => x.opening?.toList.flatMap (·.bindings x.name)
    readOnly := (h.inputs.filter (·.mode.isEmpty)).map Parameter.name, declaration := h.declaration.header }

def Exits (h : Header) (mode : ArithmeticMode) (qualifier : String) (out : LogicalExits) :=
  ∃ param, FloatParameter h.declaration.procedure.get!.name param ∧ completion h mode qualifier param = out

theorem exits_iff : Header.exits h m q = .ok out ↔ Exits h m q out := by
  unfold Header.exits Exits FloatParameter completion release
  dsimp only
  by_cases named : h.declaration.procedure.get!.name.contains ':' <;>
    simp only [named,Bool.false_eq_true,↓reduceIte,except_bind_ok,CoreSyntax.Types.declaredProc_iff,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨a,parsed,p,value,e⟩; exact ⟨p,⟨a,parsed,value⟩,e⟩
  · rintro ⟨p,⟨a,parsed,value⟩,e⟩; exact ⟨a,parsed,p,value,e⟩

theorem release_mem (h : Header) (fields : List String) :
    n ∈ release h fields ↔ n ∈ namesWith h.inputs "take" ∧ n ∉ fields := by
  simp [release,namesWith,List.mem_map,and_assoc]
  constructor
  · rintro ⟨x,mem,no,taken,rfl⟩
    exact ⟨⟨_,mem,taken,rfl⟩,no⟩
  · rintro ⟨⟨x,mem,taken,rfl⟩,no⟩
    exact ⟨x,mem,no,taken,rfl⟩

/-- A change to the written operands requires the successful exit
    and all of its explicitly required prefix. -/
theorem completion_requires_success (x : LogicalExits) (ok : Bool) (es : List Vive.Surface.Expr)
    (changed : x.complete ok es ≠ es) :
    ok = true ∧ es ≠ [] ∧ es.length + x.resultDefaults.length = x.success.length := by
  cases es with
  | nil => contradiction
  | cons e es =>
    by_cases h : x.canComplete ok (e::es).length
    · simp only [LogicalExits.canComplete, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.1.1,by simp,h.2⟩
    · exact (changed (by rw [LogicalExits.complete,if_neg h])).elim

theorem Exits.clear_success (h : Exits source m q out) :
    n ∈ out.clearSuccess ↔ n ∈ namesWith source.inputs "take" ∧ n ∉ out.success := by
  obtain ⟨_,_,rfl⟩ := h
  exact release_mem _ _

theorem Exits.clear_failure (h : Exits source m q out) :
    n ∈ out.clearFailure ↔ n ∈ namesWith source.inputs "take" ∧ n ∉ out.failure := by
  obtain ⟨_,_,rfl⟩ := h
  exact release_mem _ _

/-- An opening binds the input's own place and keeps the written
    selector in declaration order. An empty selector opens the record. -/
theorem opening_binding (o : InputOpening) :
    o.bindings root = [⟨o.site.token root,root,.fields o.fields,[]⟩] := rfl

/-- The entry aliases refer to the same live inputs whose modes determine
    read permission and cleanup on both exits. -/
theorem Exits.opening (h : Exits source m q out) (valid : Checked defaults source) :
    b ∈ out.openings ↔ ∃ x ∈ source.inputs, x.mode ≠ "out" ∧
      ∃ o, x.opening? = some o ∧ b ∈ o.bindings x.name := by
  obtain ⟨_,_,rfl⟩ := h
  simp [completion,List.mem_flatMap]
  constructor
  · rintro ⟨x,mem,site,mark,eq⟩
    refine ⟨x,mem,?_,site,mark,eq⟩
    obtain ⟨_,_,⟨empty,_⟩ | ⟨_,_,_,_,_,inputs,_⟩⟩ := valid
    · simp [empty] at mem
    rw [inputs] at mem
    exact bne_iff_ne.mp (List.mem_filter.mp mem).2
  · rintro ⟨x,mem,_,site,mark,eq⟩
    exact ⟨x,mem,site,mark,eq⟩

theorem Exits.read_only (h : Exits source m q out) :
    n ∈ out.readOnly ↔ ∃ x ∈ source.inputs, x.mode.isEmpty ∧ x.name = n := by
  obtain ⟨_,_,rfl⟩ := h
  simp [completion,List.mem_map,and_assoc]

/-- A live input that the caller keeps implicit is absent from both
    explicit result sets and from the cleanup list on either exit. -/
theorem Checked.retained (h : Checked defaults source) (member : x ∈ source.inputs) (keep : x.mode ≠ "take") :
    x.name ∉ source.outputs.map Parameter.name ∧ x.name ∉ source.failure ∧ x.name ∉ namesWith source.inputs "take" := by
  obtain ⟨_,_,⟨empty,_⟩ | ⟨p,_,_,_,legal,inputs,outputs,failure,_⟩⟩ := h
  · simp [empty] at member
  rw [inputs] at member
  obtain ⟨in_,live⟩ := List.mem_filter.mp member
  obtain ⟨no,other⟩ := Headers.retained legal in_ (bne_iff_ne.mp live) keep
  rw [outputs,failure,inputs]
  refine ⟨no,other,?_⟩
  intro taken
  obtain ⟨y,seen,eq⟩ := List.mem_map.mp taken
  obtain ⟨arg,mode⟩ := List.mem_filter.mp seen
  have first := original legal (List.mem_filter.mp arg).1
  rw [eq,original legal in_] at first
  cases Option.some.inj first
  exact keep (beq_iff_eq.mp mode)

theorem Exits.retained (h : Exits source m q out) (valid : Checked defaults source)
    (member : x ∈ source.inputs) (keep : x.mode ≠ "take") :
    x.name ∉ out.success ∧ x.name ∉ out.failure ∧ x.name ∉ out.clearSuccess ∧ x.name ∉ out.clearFailure := by
  obtain ⟨yes,no,taken⟩ := valid.retained member keep
  have clear_ : x.name ∉ out.clearSuccess := fun bad => taken (h.clear_success.mp bad).1
  have error_ : x.name ∉ out.clearFailure := fun bad => taken (h.clear_failure.mp bad).1
  obtain ⟨_,_,rfl⟩ := h
  exact ⟨yes,no,clear_,error_⟩

end ViveProofs.Parser.Headers
