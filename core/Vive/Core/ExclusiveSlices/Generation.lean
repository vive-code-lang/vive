-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices.Parameters
import Vive.Core.SourceScope.Visibility

/-! A predicate on the direct kernels, edit workers and lowered groups holds for every member of a fresh slice expansion. -/
namespace Vive.Core.ExclusiveSlices
open Result

theorem generationWith {P : Proc → Prop} (done : lower p headers interfaces ns retain templates = .ok (q,ws,a,rs))
    (inputs : ∀ d ∈ p.procs, P d)
    (kernel : ∀ {d}, FreshSignature d → P d)
    (edited : ∀ {base scope n src name site issuer target d kind v r}, ProcedureScope.bind p.procs = .ok base →
      base.addImports (headers ++ interfaces.map (·.source)) = .ok scope → scope.resolveAt site issuer target = .ok d →
      editWorker n src name d kind = .ok (v,r) → P (placed ns v))
    (grouped : ∀ {scope ids edits n pairs bound d group}, d ∈ p.procs →
      lowerProc p.records scope ids edits n pairs bound d = .ok group → ∀ q ∈ group.members, P q) :
    ∀ d ∈ q.procs, P d := by
  cases emission done with
  | unchanged => exact inputs
  | expanded _ _ bind_ imports editors groups ops =>
    intro d mem
    rcases List.mem_append.mp mem with op | member
    · cases ops _ op with
      | kernel ok => exact kernel ok.toFreshSignature
      | editor hit =>
        obtain ⟨_,_,_,_,_,_,selected,made⟩ := editTargets_produced editors _ hit
        exact edited bind_ imports selected made
    obtain ⟨g,hit,inside⟩ := List.mem_flatMap.mp member
    obtain ⟨_,source,made⟩ := mapM_produced groups hit
    exact grouped source made d inside

theorem generation {P : Proc → Prop} (done : lower p [] [] "" = .ok (q,ws,a,rs))
    (inputs : ∀ d ∈ p.procs, P d)
    (kernel : ∀ {d}, FreshSignature d → P d)
    (edited : ∀ {scope n src name d kind v r}, ProcedureScope.bind p.procs = .ok scope → d ∈ scope.procs →
      editWorker n src name d kind = .ok (v,r) → P v)
    (grouped : ∀ {scope ids edits n pairs bound d group}, d ∈ p.procs →
      lowerProc p.records scope ids edits n pairs bound d = .ok group → ∀ q ∈ group.members, P q) :
    ∀ d ∈ q.procs, P d := by
  refine generationWith done inputs kernel ?_ grouped
  intro base scope n src name site issuer target d kind v r bound extended found made
  cases Except.ok.inj (show Except.ok base = .ok scope from extended)
  rcases ProcedureScope.resolveAt_origin found with ⟨_,own⟩ | ⟨member,_⟩
  · exact edited bound ((ProcedureScope.bind_lexical bound).resolves own) made
  · exact edited bound member made

end Vive.Core.ExclusiveSlices
