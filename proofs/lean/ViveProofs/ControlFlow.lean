-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ControlFlow.Declarations
import ViveProofs.ControlFlow.Patterns
import ViveProofs.ControlFlow.Preparation
import ViveProofs.ControlFlow.Relocation
import ViveProofs.ControlFlow.Frames

/-! Integrity of control destinations from authored labels through
    the checked instruction array. -/
namespace ViveProofs.ControlFlow

open Vive.Core Check

private theorem routed {b : Elaboration.Body} (ok : Labelled b.decl) (s : Admission.CallScope) :
    Labelled (s.apply b).decl := by
  unfold Admission.CallScope.apply
  dsimp only
  split
  · constructor
    · simpa using ok.entry
    intro x h
    simp only [List.mem_append] at h
    simp only [Array.size_mapIdx]
    rcases h with left | right
    · obtain ⟨⟨pc,op,edge⟩,_,has⟩ := List.mem_filterMap.mp left
      dsimp only at has
      split at has <;> try contradiction
      split at has <;> try contradiction
      cases Option.some.inj has
      rename_i fits
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp fits).2
    · exact ok.labels x right
  · exact ok

private theorem aligned_input (checked : checkDecl p d concrete = .ok ())
    (leaf : d.nativeLeaf = none) (normal : d.isMethod = false)
    (done : Admission.resolveBody p scope methods d = .ok out) :
    ∃ image code, let r := Admission.resolution p scope image
      r.code = .ok code ∧ Aligned r.decl code ∧
      PlaceOperands.lower image.places scope r.decl code = (out.decl,out.code) := by
  have start := declared checked leaf normal
  unfold Admission.resolveBody at done
  simp only [leaf,normal,Option.isSome_none,Bool.false_or,Bool.false_eq_true,if_false,pure_bind] at done
  obtain ⟨worker,dispatch,done⟩ := Result.bind_ok done
  obtain ⟨⟨body,names⟩,matched,done⟩ := Result.bind_ok done
  obtain ⟨image,prep,done⟩ := Result.bind_ok done
  obtain ⟨code,resolved,done⟩ := Result.bind_ok done
  have shape := resolution_aligned (routed (prepared (patterns (dispatched start dispatch) matched) prep) scope) resolved
  refine ⟨scope.apply image,code,resolved,shape,?_⟩
  cases Except.ok.inj done
  rfl

/-- The input of place lowering in a resolved ordinary body has an
    entry, and every jump and both arms of every step land on an
    instruction. Declaration checking supplies all required bounds. -/
theorem before_placement (checked : checkDecl p d concrete = .ok ())
    (leaf : d.nativeLeaf = none) (normal : d.isMethod = false)
    (done : Admission.resolveBody p scope methods d = .ok out) :
    ∃ image code, let r := Admission.resolution p scope image
      r.code = .ok code ∧ Graph code ∧
      PlaceOperands.lower image.places scope r.decl code = (out.decl,out.code) := by
  obtain ⟨image,code,read,aligned,next⟩ := aligned_input checked leaf normal done
  exact ⟨image,code,read,aligned.toGraph,next⟩

/-- Whole-body resolution, including the additional edge blocks used
    to unpack and reassemble product operands. -/
theorem resolved (checked : checkDecl p d concrete = .ok ())
    (leaf : d.nativeLeaf = none) (normal : d.isMethod = false)
    (done : Admission.resolveBody p scope methods d = .ok out) : Aligned out.decl out.code := by
  obtain ⟨image,code,_,valid,eq⟩ := aligned_input checked leaf normal done
  have placed := Placement.aligned (plan := image.places) (scope := scope) valid
  rw [eq] at placed
  exact placed

/-- Admission either obtains an instruction graph or processes the
    empty code of a native declaration or method. -/
def Worker (d : Proc) (code : Array Instr) :=
  (d.nativeLeaf.isSome || d.isMethod) ∧ code = #[] ∨ Aligned d code

theorem resolution_worker (checked : checkDecl p d concrete = .ok ())
    (done : Admission.resolveBody p scope methods d = .ok out) : Worker out.decl out.code := by
  by_cases header : d.nativeLeaf.isSome || d.isMethod
  · unfold Admission.resolveBody at done
    rw [if_pos header] at done
    left
    repeat' first
      | cases Except.ok.inj done; exact ⟨header,rfl⟩
      | obtain ⟨_,_,done⟩ := Result.bind_ok done
      | split at done
  · right
    simp at header
    exact resolved checked header.1 header.2 done

theorem Worker.body (w : Worker d code) (leaf : d.nativeLeaf.isNone) (normal : d.isMethod = false) :
    Aligned d code := by
  rcases w with ⟨h,_⟩ | valid
  · simp [Option.isNone_iff_eq_none.mp leaf,normal] at h
  · exact valid

theorem elaboration_worker (b : Admission.Body) (input : Worker b.decl b.code) :
    let out := b.elaborate callees quiet
    Worker out.decl out.code := by
  by_cases h : b.decl.nativeLeaf.isSome || b.decl.isMethod
  · simpa only [Admission.Body.elaborate,if_pos h]
  · simp only [Admission.Body.elaborate,if_neg h]
    rcases input with ⟨impossible,_⟩ | normal
    · contradiction
    · exact .inr (Lifetime.elaborated normal).1

/-- Any local body presented to the production flow checker has an
    in-range, source-aligned graph. This holds even if its subsequent
    slot checking or package validation issues a diagnostic. -/
theorem prepared_worker (checked : checkDeclarations p (some locals) concrete = .ok records)
    (found : .ok b ∈ (Admission.prepareBodies p locals scope methods imports).resolved) : Worker b.decl b.code := by
  obtain ⟨v,member,eq⟩ := List.mem_map.mp found
  obtain ⟨d,local_,hit⟩ := List.mem_map.mp member
  have valid := (local_decl (declaration_local checked local_)).1
  cases v with
  | error _ => contradiction
  | ok raw =>
    cases Except.ok.inj eq
    exact elaboration_worker _ (resolution_worker valid hit)

theorem candidate {o : Admission.Origin} (accepted : o.Produces p concrete excluded out)
    (member : signature ∈ o.source.procs) (run : Admission.resolveBody o.source o.scope o.raw.methods signature = .ok b) :
    Worker (o.candidate b).decl (o.candidate b).code :=
  elaboration_worker _ (resolution_worker (local_decl (declaration_local accepted.declarations member)).1 run)

theorem produced {o : Admission.Origin} (accepted : o.Produces p concrete excluded out)
    (mem : q ∈ out.procs) (leaf : q.decl.nativeLeaf.isNone) (normal : q.decl.isMethod = false) :
    Aligned q.decl q.code := by
  obtain ⟨sig,here,b,run,frame⟩ := accepted.frame mem
  obtain ⟨noLeaf,body⟩ := same_header frame leaf normal
  exact aligned_frame frame ((candidate accepted here run).body noLeaf body)

/-- The whole-program checker issues nonempty executable bodies with
    source lines, named labels and both raw step targets in range.
    This also covers the graph after SSA operand renaming. -/
theorem checked (ok : Vive.Core.check p = .ok out) (mem : q ∈ out.procs)
    (leaf : q.decl.nativeLeaf.isNone) (normal : q.decl.isMethod = false) : Aligned q.decl q.code := by
  obtain ⟨origin,produces⟩ := check_bodies ok
  exact produced produces mem leaf normal

theorem rechecked {image : KeyLower.ConcreteImage} (ok : image.recheck = .ok out) (mem : q ∈ out.procs)
    (leaf : q.decl.nativeLeaf.isNone) (normal : q.decl.isMethod = false) : Aligned q.decl q.code := by
  obtain ⟨origin,produces⟩ := image.recheck_bodies ok
  exact produced produces mem leaf normal

end ViveProofs.ControlFlow
