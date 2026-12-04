-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Virtual
import ViveProofs.Scheduling.Relabel

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Machine (Frame Continuation Next)

namespace Virtual

def map (p : Checked) : Relabel := ⟨id,worker p,fun _ => rfl⟩

theorem resolve {p : Checked} (free : name ≠ symbol p) :
    Machine.findProc (graph p) name = (Machine.findProc p name).map (worker p) := by
  unfold Machine.findProc
  rw [find]
  have ne : ((service (symbol p)).decl.name == name) = false := by
    change (symbol p == name) = false
    simp [Ne.symm free]
  rw [ne]
  cases p.findProc? name <;> rfl

variable {p : Checked} {f : Frame}

theorem named (mem : f.proc ∈ p.procs) : (map p).Resolves p (graph p) f.proc.code[f.pc]? := by
  unfold Relabel.Resolves
  split
  · exact resolve (reserved mem (by assumption))
  · trivial

theorem unchanged (h : request f = false) :
    (worker p f.proc).code[f.pc]? = f.proc.code[f.pc]? := by
  rw [worker,copied]
  split
  · rfl
  · rename_i no
    have impossible {y n} : f.proc.code[f.pc]? ≠ some (.step .joinStart y n) := by
      intro here
      simp [request,here,no] at h
    cases at_ : f.proc.code[f.pc]? with
    | none => rfl
    | some ins =>
      unfold insert
      cases ins <;> try rfl
      case step op _ _ =>
        cases op <;> first | rfl | exact (impossible at_).elim

theorem advance (mem : f.proc ∈ p.procs) (h : request f = false) :
    Machine.advance (graph p) pol ((map p).frame f) ((map p).stack ks) m =
      (Machine.advance p pol f ks m).map (map p).next :=
  (map p).machine (unchanged h) (named mem)

theorem plain (closed : p.procs.all (·.decl.nativeLeaf.isNone)) (here : f.proc ∈ p.procs)
    (same_ : request f = false) : ¬Provider.Call (graph p) oracle ((map p).frame f) ks m h out z := by
  intro call
  cases call with
  | @dispatch name _ _ _ _ _ _ _ _ _ _ _ site prep found leaf sent =>
    change (worker p f.proc).code[f.pc]? = _ at site
    rw [unchanged same_] at site
    rw [resolve (reserved here site)] at found
    cases loc : Machine.findProc p name <;> simp only [loc,Except.map] at found
    · contradiction
    cases Except.ok.inj found
    have local_ := List.all_eq_true.mp closed _ (List.mem_of_find?_eq_some (Provider.resolved loc))
    change (worker p _).decl.nativeLeaf.isNone = true at local_
    rw [leaf] at local_
    cases local_

end Virtual

end ViveProofs.Scheduling.Admission.Dynamic
