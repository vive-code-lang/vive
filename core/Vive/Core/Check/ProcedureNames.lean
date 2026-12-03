-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SourceScope.Names
import Vive.Core.FloatFamilyProof
import Vive.Core.Check.CallableOrder

/-! Materializing a private float family replaces one internal name by its
    two concrete widths. The reservation check excludes existing names.
    The suffix identifies the width and its removal identifies the parent. -/
namespace Vive.Core.Admission
open Result

private abbrev Fresh (scope : ProcedureScope) (d : Proc) :=
  ∀ precision, ¬scope.names.contains (d.floatInstanceName precision)

private theorem located {α : Type} {r : Result α} {v : α} (h : problemAt loc r = .ok v) : r = .ok v := by
  cases r with
  | error _ => cases h
  | ok _ => exact h

private theorem fresh_widths (done : Check.floatImplementations scope d = .ok emitted) :
    Fresh scope d := by
  obtain ⟨t,_,_,params,_,_,_⟩ := FloatFamilies.materialized _ _ _ done
  unfold Check.floatImplementations at done
  obtain ⟨_,check,_⟩ := bind_ok done
  obtain ⟨_,_,check⟩ := bind_ok (located check)
  by_cases allowed : (d.isPrivate && d.keyParams.isEmpty && d.orderParams.isEmpty &&
      d.nativeLeaf.isNone && d.byteMap.isNone && d.tabulate.isNone) = true
  · simp only [allowed, if_true, pure_bind, params] at check
    obtain ⟨_,run,_⟩ := bind_ok check
    intro w hit
    cases w with
    | binary32 => simp [floatFamilyDomain, List.forIn_cons, hit] at run; cases run
    | binary64 =>
      cases first : scope.names.contains (d.floatInstanceName .binary32) <;>
        simp [floatFamilyDomain, List.forIn_cons, first, hit] at run <;> cases run
  · simp [allowed] at check; cases check

private theorem same_parent {p q : Proc} (eq : p.floatInstanceName a = q.floatInstanceName b) :
    p.name = q.name := by
  have bytes : (p.name ++ "@").data ++ a.spelling.data = (q.name ++ "@").data ++ b.spelling.data :=
    congrArg String.data eq
  have len : a.spelling.data.length = b.spelling.data.length := by cases a <;> cases b <;> rfl
  have total := congrArg List.length bytes
  simp only [List.length_append, len] at total
  have id : p.name.data ++ ['@'] = q.name.data ++ ['@'] :=
    (List.append_inj bytes (Nat.add_right_cancel total)).1
  exact String.ext (List.append_cancel_right id)

private def From (scope : ProcedureScope) (d : Proc) (n : String) :=
  n = d.name ∨ ∃ width, n = d.floatInstanceName width ∧ ¬scope.names.contains n

private theorem From.same (left : From scope p n) (right : From scope q n)
    (pKnown : scope.names.contains p.name) (qKnown : scope.names.contains q.name) :
    p.name = q.name := by
  rcases left with l | ⟨a,l,free⟩ <;> rcases right with r | ⟨b,r,unused⟩
  · exact l.symm.trans r
  · exact False.elim (unused (by rw [l]; exact pKnown))
  · exact False.elim (free (by rw [r]; exact qKnown))
  · exact same_parent (l.symm.trans r)

private inductive Emitted (scope : ProcedureScope) : List Proc → List String → Prop
  | nil : Emitted scope [] []
  | keep {ds ns} (d : Proc) (tail : Emitted scope ds ns) : Emitted scope (d :: ds) (d.name :: ns)
  | widths {ds ns} (fresh : Fresh scope d) (tail : Emitted scope ds ns) :
      Emitted scope (d :: ds) (d.floatInstanceName .binary32 :: d.floatInstanceName .binary64 :: ns)

private theorem Emitted.unchanged (scope : ProcedureScope) (ds : List Proc) :
    Emitted scope ds (ds.map Proc.name) := by
  induction ds with
  | nil => exact .nil
  | cons d _ ih => exact .keep d ih

private theorem Emitted.append (a : Emitted scope ds ns) (b : Emitted scope rest names) :
    Emitted scope (ds ++ rest) (ns ++ names) := by
  induction a with
  | nil => exact b
  | keep d _ ih => exact .keep d ih
  | widths f _ ih => exact .widths f ih

private theorem Emitted.origin (e : Emitted scope ds ns) (inside : n ∈ ns) :
    ∃ d ∈ ds, From scope d n := by
  induction e with
  | nil => simp at inside
  | keep d _ ih =>
    rcases List.mem_cons.mp inside with rfl | rest
    · exact ⟨d,.head _,.inl rfl⟩
    · obtain ⟨x,mem,h⟩ := ih rest
      exact ⟨x,.tail _ mem,h⟩
  | widths f _ ih =>
    rcases List.mem_cons.mp inside with rfl | rest
    · exact ⟨_,.head _,.inr ⟨_,rfl,f _⟩⟩
    rcases List.mem_cons.mp rest with rfl | rest
    · exact ⟨_,.head _,.inr ⟨_,rfl,f _⟩⟩
    obtain ⟨x,mem,h⟩ := ih rest
    exact ⟨x,.tail _ mem,h⟩

private theorem Emitted.separate (e : Emitted scope ds ns) (output : From scope d n)
    (once : d.name ∉ ds.map Proc.name) (known : ∀ x ∈ d :: ds, scope.names.contains x.name) :
    n ∉ ns := by
  intro mem
  obtain ⟨x,src,occurs⟩ := e.origin mem
  exact once (List.mem_map.mpr
    ⟨x,src,occurs.same output (known x (.tail _ src)) (known d (.head _))⟩)

private theorem Emitted.unique (e : Emitted scope ds ns) (unique : (ds.map Proc.name).Nodup)
    (known : ∀ x ∈ ds, scope.names.contains x.name) : ns.Nodup := by
  induction e with
  | nil => simp
  | keep d tail ih =>
    obtain ⟨once,nd⟩ := List.nodup_cons.mp unique
    exact List.nodup_cons.mpr
      ⟨tail.separate (.inl rfl) once known, ih nd (fun x m => known x (.tail _ m))⟩
  | widths fresh tail ih =>
    obtain ⟨once,nd⟩ := List.nodup_cons.mp unique
    have left := tail.separate (.inr ⟨_,rfl,fresh .binary32⟩) once known
    have right := tail.separate (.inr ⟨_,rfl,fresh .binary64⟩) once known
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨right,ih nd (fun x m => known x (.tail _ m))⟩⟩
    intro mem
    rcases List.mem_cons.mp mem with eq | mem
    · exact FloatFamilies.distinctNames _ eq
    · exact left mem



/-- The compiler's actual source and imported headers have distinct internal
    names when they enter body checking, in both positional and stable mode. -/
theorem bound_unique (done : bindBodies p recheck imports memo = .ok bound) :
    (bound.source.procs.map Proc.name).Nodup := by
  unfold bindBodies at done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨⟨input,workers,authored,residents⟩,_,done⟩ := bind_ok done
  obtain ⟨base,start,done⟩ := bind_ok done
  obtain ⟨scope,deps,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨locals,loop,done⟩ := bind_ok done
  obtain ⟨ordered,scopeFacts⟩ := ProcedureScope.imports_wellNamed (ProcedureScope.bind_wellNamed start) deps
  have builds : Emitted scope ([] ++ base.procs) (locals.reverse.map Proc.name) := by
    refine ProcedureScope.scan_prefix (fun ds (ps : List Proc) => Emitted scope ds (ps.reverse.map Proc.name))
      ?_ .nil loop
    intro prior d state out ok step
    split at step
    · obtain ⟨bodies,accepted,step⟩ := bind_ok step
      have fresh := fresh_widths accepted
      obtain ⟨_,a,b,_,rfl,x,y⟩ := FloatFamilies.materialized _ _ _ accepted
      simp only [List.forIn_cons, List.forIn_nil, pure_bind] at step
      cases step
      refine ⟨_,rfl,?_⟩
      simpa [List.append_assoc, x.instanceName, y.instanceName] using ok.append (.widths fresh .nil)
    · repeat' first | obtain ⟨_,_,step⟩ := bind_ok step | split at step
      all_goals cases step
      all_goals exact ⟨_,rfl,by simpa using ok.append (.keep d .nil)⟩
  let headers := imports.members.map Member.signature
  have expanded : Emitted scope scope.procs ((locals.reverse ++ headers).map Proc.name) := by
    rw [ordered, List.map_append]
    exact builds.append (Emitted.unchanged _ _)
  have unique := expanded.unique scopeFacts.unique (fun x mem =>
    scopeFacts.reserved x.name (List.mem_map.mpr ⟨x,mem,rfl⟩))
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  cases authored <;> try simp only [pure_bind] at done
  case' some => obtain ⟨_,_,done⟩ := bind_ok done
  all_goals
    cases Except.ok.inj done
    exact unique

theorem prepared_unique (done : prepareBindings p concrete {} none excluded = .ok unit) :
    (unit.checked.procs.map (·.decl.name)).Nodup := by
  rw [prepared_names done]
  obtain ⟨bound,ready,done⟩ := bind_ok done
  obtain ⟨⟨_,_⟩,_,done⟩ := bind_ok done
  cases Except.ok.inj done
  exact bound_unique ready

end Vive.Core.Admission

namespace Vive.Core

theorem check_unique (h : check p = .ok q) : (q.procs.map (·.decl.name)).Nodup := by
  obtain ⟨_,accepted,rfl⟩ := check_prepared h
  exact Admission.prepared_unique accepted

theorem KeyLower.ConcreteImage.recheck_unique (img : KeyLower.ConcreteImage) (h : img.recheck = .ok q) :
    (q.procs.map (·.decl.name)).Nodup := by
  obtain ⟨_,accepted,rfl⟩ := img.recheck_prepared h
  exact Admission.prepared_unique accepted

end Vive.Core

