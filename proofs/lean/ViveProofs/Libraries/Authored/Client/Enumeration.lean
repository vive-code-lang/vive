-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Client.Selection
import ViveProofs.Packages.Enumeration

/-! The client inventory reports all installed ordinary instances and
    installed methods with explicit bindings or requests from selected named bodies. The
    latter characterization uses actual substituted type arguments. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Client
variable {lib : Inventory files} {s : Root lib.checked root} {q : Query lib}
private theorem projected (b : Binding s) (e : Entry lib) (r : Row s) (h : r ∈ b.project calls e) :
    r.2.val = b ∧ r.1.authored = e ∧ r.1.types ∈ tuples calls b e := by
  obtain ⟨ts,tup,eq⟩ := List.mem_filterMap.mp h
  by_cases have_ : Resolves ⟨e,ts⟩ b
  · simp only [Binding.install?,have_,↓reduceDIte,Option.map_some,Option.some.injEq] at eq
    have same_ : (⟨⟨e,ts⟩,⟨b,have_⟩⟩ : Row s)=r := Option.some.inj eq
    rw [←same_]
    exact ⟨rfl,rfl,tup⟩
  · simp [Binding.install?,have_] at eq
private theorem requests : q.types∈requestedTuples calls q.authored ↔ request q∈calls := by
  constructor
  · intro here
    obtain ⟨⟨n,ts⟩,mem,types⟩ := List.mem_map.mp here
    obtain ⟨mem,named⟩ := List.mem_filter.mp mem
    have name_ : n=methodName q.authored := eq_of_beq named
    change ts = q.types at types
    subst n; subst ts; exact mem
  · intro mem
    refine List.mem_map.mpr ⟨request q,List.mem_filter.mpr ⟨mem,?_⟩,rfl⟩
    exact beq_self_eq_true _
def Declared (q : Query lib) := q.types∈explicitTuples q.authored
private theorem method (h : q.proc.isMethod) (b : Binding s) :
    q.types∈tuples calls b q.authored ↔ request q∈calls ∨ Declared q := by
  change (q.authored.val.proc.isMethod=true) at h
  simp only [tuples,if_pos h,Packages.mem_eraseDups,List.mem_append,requests,Declared]
def Called (s : Root lib.checked root) (q : Query lib) :=
  ∃ b ∈ s.bindings, ∃ xs, b.before.calleesAt b.inst.types=.ok xs ∧ request q∈xs
private theorem called : Called s q ↔ request q∈s.bindings.flatMap Binding.calls := by
  constructor
  · rintro ⟨b,mem,xs,h,in_⟩
    exact List.mem_flatMap.mpr ⟨b,mem,by simpa [Binding.calls,h,Except.toOption] using in_⟩
  · intro h
    obtain ⟨b,found,req⟩ := List.mem_flatMap.mp h
    exact ⟨b,found,b.requested req⟩
theorem Installed.exact (r : Installed s q) :
    ⟨q,r⟩ ∈ Root.rows lib s ↔ r.val∈s.bindings ∧ (q.proc.isMethod → Called s q ∨ Declared q) := by
  constructor
  · intro h
    obtain ⟨b,available,h⟩ := List.mem_flatMap.mp h
    obtain ⟨e,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨same,who,asked⟩ := projected b e ⟨q,r⟩ h
    change q.authored=e at who
    subst e
    exact ⟨same.symm ▸ available,fun m => ((method m b).mp asked).imp_left called.mpr⟩
  · rintro ⟨available,uses⟩
    apply r.reported available
    cases h : q.proc.isMethod
    · have ts := (r.ordinary h).1
      change q.authored.val.proc.isMethod=false at h
      simp [tuples,h,ts]
    · exact (method h r.val).mpr ((uses h).imp_left called.mp)
end Client

end ViveProofs.Libraries.Authored
