-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Provenance
import Vive.Core.Check.Decoration

/-! Exact source body, call plan and pre-allocation frame supplied by
    ordinary declaration checking. Package imports and caching have
    different provenance, so this relation concerns closed checks. -/

namespace Vive.Core.Admission

open Result

structure Origin where
  source : Program
  scope : ProcedureScope
  raw : Checked

def Origin.batch (o : Origin) := prepareBodies o.source o.source.procs o.scope o.raw.methods {}

/-- The intermediate program may include synthesized declarations.
    They and the record declarations are checked before every body is
    resolved and admitted in order. -/
structure Origin.Produces (o : Origin) (p : Program) (concrete : Bool) (excluded : Std.HashSet String)
    (checked : Checked) : Prop where
  records : o.source.records = p.records
  declarations : Check.checkDeclarations o.source (some o.source.procs) concrete = .ok o.raw.records
  bodies : o.batch.resolved.mapM (o.batch.inspect excluded) = .ok o.raw.procs
  image : checked = Methods.inheritPromises (ByteLiterals.intern o.raw)

private theorem unpack (source : Program) (locals : List Proc) (scope : ProcedureScope) (methods : MethodTable)
    (run : (prepareBodies source locals scope methods {}).check locals none excluded = .ok (procs,rows))
    (list : locals = source.procs) (records : source.records = p.records)
    (declared : Check.checkDeclarations source (some locals) concrete = .ok rs)
    (image : checked = Methods.inheritPromises (ByteLiterals.intern {
      records := rs, procs := procs ++ [], methods, residentEdits := edits })) :
    ∃ o : Origin, o.Produces p concrete excluded checked := by
  let raw : Checked := {records := rs,procs,methods,residentEdits := edits}
  subst locals
  refine ⟨⟨source,scope,raw⟩,records,declared,?_,by simpa using image⟩
  simp only [Bodies.check] at run
  obtain ⟨_,ok,done⟩ := bind_ok run
  cases Except.ok.inj done
  exact ok

theorem prepared_bodies (done : prepareBindings p concrete {} none excluded = .ok unit) :
    ∃ o : Origin, o.Produces p concrete excluded unit.checked := by
  obtain ⟨_,_,_,_,_,_,_,same,_,names,declared,run,image⟩ := prepared_batch done
  exact unpack _ _ _ _ run (by simpa using names.symm) same declared image

private theorem produced {xs : List α} {f : α → Result β} {ys : List β}
    (done : xs.mapM f = .ok ys) (hit : y ∈ ys) : ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases Except.ok.inj done; contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at done
    obtain ⟨v,h,done⟩ := bind_ok done
    obtain ⟨vs,t,done⟩ := bind_ok done
    cases Except.ok.inj done
    rcases List.mem_cons.mp hit with rfl | hit
    · exact ⟨x,List.mem_cons_self,h⟩
    obtain ⟨a,ha,k⟩ := ih t hit
    exact ⟨a,List.mem_cons_of_mem _ ha,k⟩

theorem Origin.Produces.procedure {o : Origin} (accepted : o.Produces p concrete excluded checked)
    (hit : q ∈ o.raw.procs) :
    ∃ signature ∈ o.source.procs, ∃ b,
      resolveBody o.source o.scope o.raw.methods signature = .ok b ∧
      o.batch.inspect excluded (.ok (b.elaborate o.batch.callees o.batch.withoutErr)) = .ok q := by
  obtain ⟨item,member,inspection⟩ := produced accepted.bodies hit
  change item ∈ ((o.source.procs.map (resolveBody o.source o.scope o.raw.methods)).map
    fun result => result.map (Body.elaborate o.batch.callees o.batch.withoutErr)) at member
  obtain ⟨v,h,rfl⟩ := List.mem_map.mp member
  obtain ⟨s,hSource,resolve⟩ := List.mem_map.mp h
  cases v with
  | error _ => contradiction
  | ok b => exact ⟨s,hSource,b,resolve,inspection⟩

/-- The graph is allocated exactly once from the candidate instructions.
    For an executable body, its masks and requirements come directly
    from flow checking in the visible operand scope. -/
theorem Bodies.inspection {c : Bodies} (hit : c.inspect excluded (.ok b) = .ok q) :
    q.decl = b.decl ∧ q.graph = SSA.build b.decl b.code c.signatures ∧
    (b.decl.nativeLeaf.isNone → b.decl.isMethod = false →
      Check.flow c.program b.input b.code c.withoutErr (c.plan b) =
        .ok (q.cleanup,q.occupancy,q.implicitForgets)) := by
  unfold inspect at hit
  obtain ⟨_,done,hit⟩ := bind_ok hit
  cases Except.ok.inj done
  obtain ⟨_,ok,hit⟩ := bind_ok hit
  cases Except.ok.inj hit
  unfold admit at ok
  split at ok
  · rename_i either
    cases Except.ok.inj ok
    refine ⟨rfl,rfl,?_⟩
    intro leaf method
    simp [Option.isNone_iff_eq_none.mp leaf,method] at either
  simp only [pure_bind] at ok
  obtain ⟨⟨u,v,f⟩,flow,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  exact ⟨rfl,rfl,fun _ _ => flow⟩

theorem Origin.Produces.raw_member {o : Origin} (accepted : o.Produces p concrete excluded checked)
    (hit : q ∈ checked.procs) : ∃ raw ∈ o.raw.procs, undecorated raw = undecorated q := by
  apply List.mem_map.mp
  rw [← intern_undecorated,← inherit_undecorated,← accepted.image]
  exact List.mem_map.mpr ⟨q,hit,rfl⟩

def Origin.candidate (o : Origin) (b : Body) := b.elaborate o.batch.callees o.batch.withoutErr

/-- Per-procedure provenance for the final compiler graph. The
    intermediate declaration differs only in local literal regions
    and the inherited deadlock-freedom promise. -/
structure Origin.Frame (o : Origin) (q : CheckedProc) (b : Body) : Prop where
  decl : beforePromising q.decl = beforePromising b.decl
  graph : q.graph = SSA.build b.decl b.code o.batch.signatures
  flow : q.decl.nativeLeaf.isNone → q.decl.isMethod = false →
    Check.flow o.source b.input b.code o.batch.withoutErr (o.batch.plan b) =
      .ok (q.cleanup,q.occupancy,q.implicitForgets)

theorem Origin.Produces.frame {o : Origin} (accepted : o.Produces p concrete excluded checked)
    (hit : q ∈ checked.procs) :
    ∃ signature ∈ o.source.procs, ∃ b, resolveBody o.source o.scope o.raw.methods signature = .ok b ∧
      o.Frame q (o.candidate b) := by
  obtain ⟨raw,member,decorate⟩ := accepted.raw_member hit
  obtain ⟨sig,hs,b,resolve,inspection⟩ := accepted.procedure member
  obtain ⟨decl,graph,flow⟩ := Bodies.inspection inspection
  have same : beforePromising q.decl = beforePromising (o.candidate b).decl :=
    (congrArg CheckedProc.decl decorate.symm).trans (congrArg beforePromising decl)
  refine ⟨sig,hs,b,resolve,same,(congrArg CheckedProc.graph decorate.symm).trans graph,?_⟩
  have leaf := congrArg Proc.nativeLeaf same
  change q.decl.nativeLeaf = (o.candidate b).decl.nativeLeaf at leaf
  have method := congrArg Proc.isMethod same
  change q.decl.isMethod = (o.candidate b).decl.isMethod at method
  have masks := congrArg (fun p : CheckedProc => (p.cleanup,p.occupancy,p.implicitForgets)) decorate
  change (raw.cleanup,raw.occupancy,raw.implicitForgets) = (q.cleanup,q.occupancy,q.implicitForgets) at masks
  rw [leaf,method,← masks]
  exact flow

theorem Origin.Frame.reads {o : Origin} (f : o.Frame q b) (pc : Nat) :
    ∃ r : ReadMap, q.code[pc]? = b.code[pc]?.map r.instruction := by
  rw [CheckedProc.code,f.graph]
  exact SSA.build_reads _ _ _ _ pc

end Vive.Core.Admission

namespace Vive.Core

theorem check_bodies (done : check p = .ok q) :
    ∃ o : Admission.Origin, o.Produces p false {} q := by
  obtain ⟨_,prepared,rfl⟩ := check_prepared done
  exact Admission.prepared_bodies prepared

theorem KeyLower.ConcreteImage.recheck_bodies {image : KeyLower.ConcreteImage} (done : image.recheck = .ok q) :
    ∃ o : Admission.Origin, o.Produces image.program true image.excludedFaults q := by
  obtain ⟨_,prepared,rfl⟩ := image.recheck_prepared done
  exact Admission.prepared_bodies prepared

end Vive.Core
