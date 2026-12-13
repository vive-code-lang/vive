-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical
import Vive.Surface.Frame.Logical.Exits
import ViveProofs.Parser.Headers.Source
import ViveProofs.CoreSyntax.Types.Declaration

/-! Exit elaboration records both result lists and the cleanup of
    precisely the consumed places absent from the chosen completion. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface.Frame (LogicalExits PlaceBinding)
open Vive.Surface.Frame.Logical (Header Parameter Schema)
open Vive.Source (ArithmeticMode)
open Declarations (except_bind_ok)

def FloatParameter (name : String) (param : Option String) :=
  if name.contains ':' then ∃ d, CoreSyntax.Types.Declaration name d ∧ (if d.floatFamily then d.params.head? else none) = param
  else none = param

def release (h : Header) (returned : List String) :=
  ((h.inputs.filter (·.mode == "take")).filter (fun p => !returned.contains p.name)).map Parameter.name

def completion (h : Header) (defaultMode : ArithmeticMode) (qualifier : String) (floatParam : Option String) : LogicalExits :=
  let success := h.outputs.map Parameter.name
  { qualifier, floatParam, masked := h.masked, arithmetic := h.declaration.wordArithmetic.getD defaultMode,
    success, resultDefaults := h.outputs.filterMap (·.defaultValue?), failure := h.failure, clearSuccess := release h success, clearFailure := release h h.failure,
    openings := h.bindings, inputGroups := h.inputGroups, headers := h.headers
    readOnly := Schema.readOnlyNames h.inputs, declaration := h.declaration.header }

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

/-- Completion requires the success exit and every required value.
    It appends just enough declared defaults to fill the result list. -/
theorem completion_requires_success (x : LogicalExits) (ok : Bool) (es : List Vive.Surface.Expr)
    (changed : x.complete ok es ≠ es) :
    ok = true ∧ es ≠ [] ∧ es.length < x.success.length ∧
      x.success.length ≤ es.length + x.resultDefaults.length ∧
      (x.complete ok es).length = x.success.length := by
  cases ok <;> cases es <;>
    simp [LogicalExits.complete, LogicalExits.defaultsAfter, Vive.Surface.Frame.defaultSuffix] at changed ⊢
  obtain ⟨nonempty, enough, used, _⟩ := changed
  simp [nonempty, enough, Nat.not_le.mpr used]
  omega

/-- On a nonempty return, the written operands precede the final
    literals in declaration order. -/
theorem completion_suffix (x : LogicalExits) (e : Vive.Surface.Expr) (rest : List Vive.Surface.Expr)
    (enough : x.success.length - (e :: rest).length ≤ x.resultDefaults.length) :
    x.complete true (e :: rest) = (e :: rest) ++
      (x.resultDefaults.drop (x.resultDefaults.length - (x.success.length - (e :: rest).length))).map
        (Vive.Surface.Frame.defaultLiteral e.site) := by
  simp only [LogicalExits.complete, LogicalExits.defaultsAfter, Vive.Surface.Frame.defaultSuffix, enough, ↓reduceIte]
  by_cases empty : x.resultDefaults = [] <;> simp [empty]

theorem Exits.clear_success (h : Exits source m q out) :
    n ∈ out.clearSuccess ↔ n ∈ namesWith source.inputs "take" ∧ n ∉ out.success := by
  obtain ⟨_,_,rfl⟩ := h
  exact release_mem _ _

theorem Exits.clear_failure (h : Exits source m q out) :
    n ∈ out.clearFailure ↔ n ∈ namesWith source.inputs "take" ∧ n ∉ out.failure := by
  obtain ⟨_,_,rfl⟩ := h
  exact release_mem _ _

private def written (h : Header) := h.inputs.filterMap (·.opening?)

private def wildcard (b : PlaceBinding) : Bool := b.names matches .fields []

def reservedNames (h : Header) : Std.HashSet String :=
  let formals := h.declaration.procedure.get!.frame.formals.map (·.name)
  let selected := (written h).flatMap fun b => match b.names with
    | .alias name => [name.text]
    | .fields names => names
    | .remaining _ => []
  Std.HashSet.ofList (formals ++ selected)

def scopedOpening (h : Header) (b : PlaceBinding) : PlaceBinding :=
  if wildcard b then {b with names := .remaining (reservedNames h)} else b

theorem bindings_eq (h : Header) : h.bindings = (written h).map (scopedOpening h) := by
  change (if (written h).any wildcard then (written h).map (scopedOpening h) else written h) = _
  split
  · rfl
  · rename_i absent
    have keep : ∀ b ∈ written h, scopedOpening h b = b := by
      intro b mem
      unfold scopedOpening
      split
      · rename_i yes
        exact (absent (List.any_eq_true.mpr ⟨b,mem,yes⟩)).elim
      · rfl
    simpa using (List.map_congr_left (g := id) keep).symm

/-- Each prepared path comes from a live input, preserving its explicit
    binding or filtering the header wildcard by the reserved names. -/
theorem Exits.opening (h : Exits source m q out) (valid : Checked defaults source) :
    b ∈ out.openings ↔ ∃ x ∈ source.inputs, x.mode ≠ "out" ∧
      ∃ marked, x.opening? = some marked ∧ scopedOpening source marked = b := by
  obtain ⟨_,_,rfl⟩ := h
  simp only [completion,bindings_eq,written,List.mem_map,List.mem_filterMap]
  constructor
  · rintro ⟨selected,⟨x,mem,mark⟩,eq⟩
    refine ⟨x,mem,?_,selected,mark,eq⟩
    obtain ⟨_,_,⟨empty,_⟩ | ⟨_,_,_,_,_,inputs,_⟩⟩ := valid
    · simp [empty] at mem
    rw [inputs] at mem
    exact bne_iff_ne.mp (List.mem_filter.mp mem).2
  · rintro ⟨x,mem,_,selected,mark,eq⟩
    exact ⟨selected,⟨x,mem,mark⟩,eq⟩

theorem Exits.headers (h : Exits source m q out) : out.headers = source.headers := by
  obtain ⟨_,_,rfl⟩ := h
  rfl

theorem Exits.read_only (h : Exits source m q out) :
    n ∈ out.readOnly ↔ ∃ x ∈ source.inputs, x.mode.isEmpty ∧ x.name = n := by
  obtain ⟨_,_,rfl⟩ := h
  rw [Std.HashSet.mem_iff_contains]
  simp [completion,Schema.readOnlyNames,Std.HashSet.contains_ofList,List.mem_map,and_assoc]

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
