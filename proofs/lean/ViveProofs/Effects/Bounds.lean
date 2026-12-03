-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Spawn

/-! Check the authored upper bound of each function against the least
    transitive spawn requirement and publish the resulting signatures. -/
namespace ViveProofs.Effects
open Vive.Surface Vive.Surface.Effects

abbrev Names := Std.HashSet String
abbrev Signatures := Std.HashMap String FunctionType

def Bounded (exports : Names) (f : CheckedFunction) :=
  f.decl.isPublic ∨ f.decl.name.text ∈ exports ∨ (annotation f).isSome

def Permits (ts : Array Token) := ∃ t ∈ ts, t.text = "spawn"

def Limited (f : CheckedFunction) :=
  ∃ fn ts, f.decl.value = .function fn ∧ fn.implementationEffects = some ts ∧ ¬Permits ts

def BodyRequires (m : CheckedModule) (f : CheckedFunction) := "spawn" ∈ f.effects ∨ ∃ n ∈ f.calls, Required m n

theorem BodyRequires.required (req : BodyRequires m f) (mem : f ∈ m.functions) : Required m f.decl.name.text := by
  rcases req with direct | ⟨callee,edge,need⟩
  · exact .direct (.inr ⟨f,mem,rfl,.inl direct⟩)
  · exact .caller ⟨f,mem,rfl,edge⟩ need

def Fits (m : CheckedModule) (exports : Names) (f : CheckedFunction) :=
  Required m f.decl.name.text → (Bounded exports f → Declared f) ∧ (Limited f → ¬BodyRequires m f)

theorem limited_iff (f : CheckedFunction) : implementationForbidsSpawn f ↔ Limited f := by
  unfold implementationForbidsSpawn Limited
  cases f.decl.value <;> simp [Permits,←Array.any_toList]
  rename_i fn
  cases fn.implementationEffects <;> simp [←Array.any_toList]

theorem needs_iff (cs : Names) (exact_ : ∀ n, cs.contains n ↔ Required m n) : bodyNeedsSpawn cs f ↔ BodyRequires m f := by
  simp [bodyNeedsSpawn,BodyRequires,←Array.any_toList,exact_]

def Authorized (m : CheckedModule) (exports : Names) := ∀ f ∈ m.functions, Fits m exports f

def missing (f : CheckedFunction) : String :=
  s!"{f.path}:{f.decl.name.line}:{f.decl.name.column}: S_EFFECT: function requires explicit spawn authority"

noncomputable section
open Classical

def reported (m : CheckedModule) (f : CheckedFunction) : CheckedFunction :=
  if Required m f.decl.name.text then {f with effects := #["spawn"]} else f

def report (m : CheckedModule) (sigs : Signatures) (f : CheckedFunction) :=
  if Required m f.decl.name.text then
    sigs.modify f.decl.name.text fun s => {s with effects := #["spawn"]}
  else sigs

def publication (m : CheckedModule) : CheckedModule :=
  {m with functions := m.functions.map (reported m),
          types := {m.types with signatures := m.functions.foldl (report m) m.types.signatures}}

def firstViolation (m : CheckedModule) (exports : Names) (fs : List CheckedFunction) :=
  fs.find? fun f => decide (¬ Fits m exports f)

private theorem publish_eq (member : ∀ n, required.contains n ↔ Required m n) (out) (f) :
    publish required exports out f =
      if Fits m exports f then .ok (out.1.push (reported m f), report m out.2 f)
      else .error (missing f) := by
  by_cases req : Required m f.decl.name.text
  · have need := (member _).mpr req
    have accept : (((f.decl.isPublic || exports.contains f.decl.name.text || (annotation f).isSome) && !declaresSpawn f) ||
        (implementationForbidsSpawn f && bodyNeedsSpawn required f)) = true ↔ ¬ Fits m exports f := by
      rw [Fits,imp_iff_right req,Classical.not_and_iff_not_or_not]
      simp [Bounded,Std.HashSet.mem_iff_contains,←declared_iff,or_assoc,limited_iff,needs_iff required member]
    by_cases bound : Fits m exports f
    · have test := Bool.eq_false_iff.mpr (fun h => accept.mp h bound)
      simp [publish,need,test,bound,reported,report,req]
      rfl
    · simp [publish,need,accept.mpr bound,bound,missing,failAt,bind,Except.bind,String.append_assoc]
      rfl
  · have need := Bool.eq_false_iff.mpr (fun h => req ((member _).mp h))
    simp [Fits,publish,need,reported,report,req]
    rfl

private theorem publish_all (member : ∀ n, required.contains n ↔ Required m n) (fs : List CheckedFunction) (out) :
    fs.foldlM (publish required exports) out =
      match firstViolation m exports fs with
      | none => .ok (out.1 ++ (fs.map (reported m)).toArray, fs.foldl (report m) out.2)
      | some f => .error (missing f) := by
  induction fs generalizing out with
  | nil => simp [firstViolation,pure,Except.pure]
  | cons f fs ih =>
    rw [List.foldlM_cons,publish_eq member]
    by_cases h : Fits m exports f
    · simp only [h,ite_true,bind,Except.bind,ih]
      unfold firstViolation
      simp [h,List.find?_cons]
    · simp [firstViolation,h,List.find?_cons,bind,Except.bind]

private theorem no_violation : firstViolation m exports fs = none ↔ ∀ f ∈ fs, Fits m exports f := by
  simp [firstViolation,List.find?_eq_none]

private theorem trivial_publication (empty : ∀ n, ¬ Required m n) : publication m = m := by
  have same : reported m = id := funext fun f => if_neg (empty _)
  have keep : report m = fun acc _ => acc := funext fun _ => funext fun _ => if_neg (empty _)
  have unchanged (fs : List CheckedFunction) : fs.foldl (report m) m.types.signatures = m.types.signatures := by
    induction fs with
    | nil => rfl
    | cons f fs ih => simpa [keep] using ih
  simp [publication,same,← Array.foldl_toList,unchanged]

/-- Output and diagnostic of the production effect checker. Declaration order
    breaks ties between violations regardless of worklist discovery order. -/
theorem check_eq (m : CheckedModule) (exports : Names) :
    check m exports = match firstViolation m exports m.functions.toList with
      | none => .ok (publication m)
      | some f => .error (missing f) := by
  obtain ⟨ns,done,_,exactly⟩ := inferred m
  have mem (n : String) : (Std.HashSet.ofList ns).contains n ↔ Required m n := by
    rw [Std.HashSet.contains_ofList,List.contains_iff_mem,exactly]
  cases ns with
  | nil =>
    have empty : ∀ n, ¬ Required m n := fun n h => by simpa using (exactly n).mpr h
    have ok : firstViolation m exports m.functions.toList = none :=
      no_violation.mpr (fun _ _ h => (empty _ h).elim)
    simp [check,done,ok,trivial_publication empty,bind,Except.bind,pure,Except.pure]
  | cons name ns =>
    simp only [check,done,bind,Except.bind,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte]
    rw [← Array.foldlM_toList, publish_all mem]
    cases firstViolation m exports m.functions.toList <;> simp [publication,← Array.toList_map,pure,Except.pure]

theorem check_success : check m exports = .ok out ↔ Authorized m exports ∧ out = publication m := by
  rw [check_eq]
  have accept : firstViolation m exports m.functions.toList = none ↔ Authorized m exports := by
    simp only [no_violation, Array.mem_toList, Authorized]
  rw [← accept]
  cases firstViolation m exports m.functions.toList <;> simp [eq_comm]

/-- Authorization by the declared public and private bounds is decidable. -/
theorem check_iff : (check m exports).isOk ↔ Authorized m exports := by
  rw [check_eq]
  have accept : firstViolation m exports m.functions.toList = none ↔ Authorized m exports := by
    simp only [no_violation, Array.mem_toList, Authorized]
  rw [← accept]
  cases firstViolation m exports m.functions.toList <;> simp <;> rfl

end

instance : Decidable (Authorized m exports) := decidable_of_iff _ check_iff

end ViveProofs.Effects
