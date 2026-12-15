-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Capabilities.Principal
import Vive.Core.Typing.Inference
import Vive.Core.Check.Names

namespace Vive.Core.Typing

namespace Authority

theorem infer_eq (run : Capabilities.states p faulty q = .ok held) : infer p q faulty = held := by
  rw [infer,run]; rfl

theorem principal (p : Checked) (q : CheckedProc) (faults : Std.HashSet String) :
    Principal p q faults (infer p q faults) := by
  intro other valid
  obtain ⟨_,hit,_⟩ := Capabilities.complete valid
  rw [infer_eq hit]
  exact Capabilities.principal hit other valid

theorem infer_iff : Protocols p q (infer p q faults) faults ↔ ∃ h, Protocols p q h faults :=
  ⟨fun ok => ⟨_,ok⟩,fun ⟨h,ok⟩ => (principal p q faults h ok).1⟩

private theorem assignment (active : protocols p) (names : (p.procs.map (·.decl.name)).Nodup)
    (mem : q ∈ p.procs) : (all p faults).getD q.decl.name {} = infer p q faults := by
  have found : p.findProc? q.decl.name = some q := findDecl?_named names mem
  rw [all,if_pos active,Std.HashMap.getD_eq_getD_getElem?,
    Checked.indexByName_eq,found]
  rfl

theorem supplied (on : protocols p) (names : (p.procs.map (·.decl.name)).Nodup) (member : q ∈ p.procs)
    (ok : ∃ held, Protocols p q held faulty) : Protocols p q ((all p faulty).getD q.decl.name {}) faulty := by
  rw [assignment on names member]
  exact infer_iff.mpr ok

theorem replace (typed : WellTyped p root notes) :
    WellTyped p root {notes with grants := all p notes.faulty} := by
  refine ⟨typed.entry,typed.procedures,typed.records,typed.fields,typed.preservation,
    typed.permissions,typed.shared,?_,typed.atProc⟩
  intro active q mem
  exact supplied active typed.procedures mem ⟨_,typed.grants active q mem⟩

theorem minimal (names : (p.procs.map (·.decl.name)).Nodup) (mem : q ∈ p.procs)
    (safe : protocols p → Protocols p q other faults) :
    ∀ (pc : Nat) ctx, ((all p faults).getD q.decl.name {})[pc]? = some ctx → other[pc]? = some ctx := by
  by_cases enabled : protocols p
  · rw [assignment enabled names mem]
    exact (principal p q faults other (safe enabled)).2
  simp [all,enabled]

end Authority
end Vive.Core.Typing
