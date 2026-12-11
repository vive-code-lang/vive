-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Allocation
import ViveProofs.Optimization.Naming.Collection
import ViveProofs.Optimization.Naming.Paths

/-! Fixed SSA inputs are exactly the initially live slots untouched by reachable definitions. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
def Untouched (d : Proc) (calls : Signatures) (retained : String → List Nat) (pc : Nat) (ins : Vive.Core.Instr) (i : Nat) :=
  Unwritten i (footprint (deferredLiteral d) pc ins (returned d ins) (cleanup d) calls retained)

def Input (d : Proc) (code : Array Vive.Core.Instr) (calls : Signatures) (retained : String → List Nat) (i : Nat) :=
  0 < code.size ∧ (d.slots[i]?.map (·.live)) = some true ∧
  ∀ pc ins, ProcFlow.Visited code pc → code[pc]? = some ins → Untouched d calls retained pc ins i

theorem input_iff (d : Proc) (code : Array Vive.Core.Instr) (calls : Signatures) (retained : String → List Nat) (i : Nat) :
    (build d code calls retained).fixedInputs[i]? = some true ↔ Input d code calls retained i := by
  by_cases pos : 0 < code.size
  case neg =>
    have emp : code = #[] := by simpa using pos
    subst code
    simp [build,Id.run,Graph.ofSites,Input]
  simp only [build_fixed _ _ _ _ pos,fixed_iff,Input,pos,true_and,Array.getElem?_map,List.getElem?_toArray]
  rw [and_congr_right_iff]
  intro _
  simp only [←Array.mem_toList_iff,collected,List.forall_mem_map,List.mem_range]
  constructor
  · intro all pc ins visit found
    obtain ⟨h,rfl⟩ := Array.getElem?_eq_some_iff.mp found
    have yes := (active_iff pos).mpr ⟨h,visit⟩
    simpa [atPC,yes,getElem!_pos code pc h,Untouched] using all pc h
  intro all pc h
  by_cases yes : (active code)[pc]? = some true
  · simp only [atPC,yes,Option.getD_some,if_true,getElem!_pos code pc h]
    exact all pc _ ((active_iff pos).mp yes).2 (getElem?_pos code pc h)
  have no : (active code)[pc]?.getD false = false := by
    cases bit : (active code)[pc]? with
    | none => rfl
    | some b => cases b <;> simp_all
  simp [atPC,no,Unwritten]

end ViveProofs.Optimization.Naming
