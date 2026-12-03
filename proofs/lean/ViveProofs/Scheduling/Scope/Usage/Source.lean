-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Source.Blocks
import ViveProofs.Scheduling.Scope
import ViveProofs.Scheduling.Workers.Location
import ViveProofs.Effects.Link.Graph

/-! S-TASK-001. Each module-local task scope retains its original
    lexical observation paths through linking. The result for the
    checked declaration therefore applies to the raw input group
    and continuation, including task scopes nested in control flow. -/
namespace ViveProofs.Scheduling.Scope.Usage.Source
open Vive.Surface
open ViveProofs.Surface.Rewrite
open Effects.Link (Procedure Published)

theorem names (h : Workers.Source.Plans p raw checked) :
    labels raw.children.toList = labels checked.children.toList :=
  mapped h.children (fun _ _ _ worker => congrArg Token.text worker.name)

/-- Both the original and resolved continuation have the same
    control paths, and each uses the original child names once. -/
theorem original (h : Block p xs ys) (admission : Admitted group ys) :
    ∃ raw checked, Parsed group xs raw ∧ Parsed group ys checked ∧ Workers.Source.Plans p raw checked ∧
      ofBlock raw.tail = ofBlock checked.tail ∧ ExactlyOnce raw := by
  obtain ⟨checked,parsed,tail⟩ := tail_checked admission
  obtain ⟨raw,source,plan⟩ := Workers.Source.authored_plan h parsed
  have one := admitted admission parsed
  have paths := blocks plan.tail tail
  refine ⟨raw,checked,source,parsed,plan,paths,?_,?_⟩
  · rw [names plan]; exact one.distinct
  · intro _ _ ran
    rw [paths] at ran
    rw [names plan]
    exact one.uses ran

theorem published (ok : Frontend.admit g provider opts = .ok front)
    (h : Published g provider opts unit decl f front.checked row fn)
    (body : f.body = .statements xs) (site : Within xs group raw) :
    ∃ plan, Parsed group raw plan ∧ ExactlyOnce plan := by
  obtain ⟨_,_,check,loc,_,_,moved⟩ := Workers.source_group h body site
  obtain ⟨plan,_,parsed,_,_,_,once⟩ := original moved (frontend_scope ok h.member check loc)
  exact ⟨plan,parsed,once⟩

/-- Each scope of a uniquely named ordinary source declaration in
    a successfully admitted module consumes a permutation of its
    distinct lexical child observations on every finite path. -/
theorem authored (ok : Frontend.admit g provider opts = .ok front) (plain : front.operations = none)
    (member : Procedure g unit decl f) (body : f.body = .statements xs) (site : Within xs group raw) :
    ∃ plan, Parsed group raw plan ∧ ExactlyOnce plan := by
  obtain ⟨_,_,row⟩ := Effects.Link.publish ok plain member
  exact published ok row body site

theorem parsed_input (names : Effects.Link.GraphNames g) (ok : Frontend.admit g provider opts = .ok front)
    (plain : front.operations = none) (unit : u ∈ g.modules) (member : d ∈ u.parsed.declarations)
    (value : d.value = .function f) (closed : f.typeParameters.isEmpty)
    (body : f.body = .statements xs) (site : Within xs group raw) :
    ∃ plan, Parsed group raw plan ∧ ExactlyOnce plan :=
  authored ok plain (names.procedure unit member value closed) body site

end ViveProofs.Scheduling.Scope.Usage.Source
