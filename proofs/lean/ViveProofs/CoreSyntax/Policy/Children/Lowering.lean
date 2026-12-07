-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices.Parameters
import ViveProofs.CoreSyntax.Policy.Children.Worker
import ViveProofs.CoreSyntax.Policy.Children.Forward
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Children.Request

/-! The two sides of a lowered call use the same relocation. Its
    ordinary formal and its actual argument occupy the relocated
    permit's slot. Native providers have no leading children. -/
namespace ViveProofs.CoreSyntax.Policy.Children
open Vive.Core ExclusiveSlices
open Ebnf.StorageCall.Children (renamed)

theorem lowerLine {source : Line} (shape : source.words = "call" :: target :: args)
    (ok : ExclusiveSlices.lowerLine rs scope ids edits n caller spans source = .ok out) :
    ∃ name ts callee, nameArg target = .ok (name,ts) ∧ scope.resolveCall caller.layoutSite name = .ok callee ∧
      ((ids.lookup callee.name = none ∧ out = source) ∨ ∃ key, ids.lookup callee.name = some key ∧
        Nonempty (Sent (ExclusiveSlices.lowerLine.get spans) n.root (renamed target key) caller callee source out)) := by
  simp [ExclusiveSlices.lowerLine,ExclusiveSlices.lowerLine.lowerCall,shape] at ok
  obtain ⟨⟨key,types⟩,given,ok⟩ := Result.bind_ok ok
  obtain ⟨callee,sel,ok⟩ := Result.bind_ok ok
  refine ⟨key,types,callee,given,sel,?_⟩
  cases h : ids.lookup callee.name with
  | none => rw [h] at ok; exact .inl ⟨rfl,(Except.ok.inj ok).symm⟩
  | some k => rw [h] at ok; exact .inr ⟨k,rfl,forwarded ok⟩

theorem Sent.selected (h : Sent fetch root worker caller callee src out)
    (f : Frame callee lowered) (limit : src.effectLimit = some ps) :
    ∃ qs, out.effectLimit = some qs ∧ Projection (children callee).length ps qs ∧
      ∀ q ∈ qs, ∃ p ∈ ps, q = shifted (children callee).length p ∧
        h.args[q.slot]? = h.before[p.slot]? ∧ lowered.args[q.slot]? = callee.args[p.slot]? := by
  have lift_ := h.policy
  rw [limit] at lift_
  obtain ⟨qs,exact_,project⟩ := lift_.applied
  have positive {count : Nat} {xs ys : List String} (ok : Inputs fetch root count xs ys) : 0 < count := by cases ok <;> decide
  refine ⟨qs,exact_,project,fun q mem => ?_⟩
  obtain ⟨p,in_,ord,rfl,actual⟩ := h.operands.policy project mem
  exact ⟨p,in_,rfl,actual,f.ordinal rfl (positive h.operands) ord⟩

theorem layouts (ok : lower p hs ext pkg retain = .ok (out,ws,a,rs)) (member : d ∈ p.procs) :
    ∃ w ∈ out.procs, Frame d w ∧ Windowed d w := by
  have none_ := lower_noChildren ok
  simp only [lower,pure_bind] at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨⟨_,_⟩,_,ok⟩ := Result.bind_ok ok
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨groups,read,ok⟩ := Result.bind_ok ok
    obtain ⟨g,made,work⟩ := Result.mapM_keeps read member
    cases Except.ok.inj ok
    exact ⟨g.worker,List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,made,List.mem_cons_self⟩),layout work⟩
  · cases Except.ok.inj ok
    have empty := List.isEmpty_iff.mp (none_ _ member)
    exact ⟨d,member,.inl ⟨by simp [empty],rfl⟩,fun h => (h empty).elim⟩

theorem frames (ok : lower p hs ext pkg retain = .ok (out,ws,a,rs)) (member : d ∈ p.procs) :
    ∃ w ∈ out.procs, Frame d w := by
  obtain ⟨w,p,ok,_⟩ := layouts ok member
  exact ⟨w,p,ok⟩

theorem provider (ok : lower p hs ext pkg retain = .ok (out,ws,a,rs)) (member : d ∈ p.procs)
    (native : d.nativeLeaf.isSome) : children d = [] := by
  obtain ⟨_,_,f⟩ := frames ok member
  by_cases bad : children d = []
  · exact bad
  rw [f.excludes bad] at native
  cases native

end ViveProofs.CoreSyntax.Policy.Children
