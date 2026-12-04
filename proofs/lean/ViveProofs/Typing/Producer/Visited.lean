-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Visits
import ViveProofs.Optimization.Naming.Paths
import ViveProofs.Typing.Producer.Local

/-! Static instruction premises range over reachable instructions.
    The mask drops dangling edges since their destinations contain
    no instructions. On checked graphs every edge is in bounds. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open Vive.ControlFlow (Path reachable)
open ProcFlow (Visited)

private def children (code : Array Instr) (pc : Nat) :=
  (Instr.successors code[pc]!).filter (· < code.size)

private def mask (code : Array Instr) :=
  (reachable code.size (children code)).toOption.getD #[]

private theorem mark {pc : Nat} (hi : pc < code.size) : (mask code)[pc]? = some true ↔ Visited code pc := by
  have eq : mask code = SSA.Builder.active code := by
    unfold mask SSA.Builder.active
    change (reachable code.size (children code)).toOption.getD #[] = (reachable code.size (children code)).toOption.get!
    cases (reachable code.size (children code)).toOption <;> rfl
  simp [eq,ViveProofs.Optimization.Naming.active_iff (show 0 < code.size by omega),hi]

def EveryVisited (code : Array Instr) (p : Op → Bool) :=
  ∀ (pc : Nat) op y n, Visited code pc → code[pc]? = some (.step op y n) → p op

theorem Every.visited (all : Every code p) : EveryVisited code p := fun i op y n _ hit => all i op y n hit

private def accepts (p : Op → Bool) (ins : Instr) := match ins with
  | .step op .. => p op
  | _ => true

private def test (code : Array Instr) (p : Op → Bool) :=
  let bits := mask code
  (List.range code.size).all fun i => bits[i]? != some true || accepts p code[i]!

private theorem test_iff : test code p ↔ EveryVisited code p := by
  simp only [test,List.all_eq_true,List.mem_range,Bool.or_eq_true,bne_iff_ne]
  constructor
  · intro all i op y n seen hit
    have hi := (Array.getElem?_eq_some_iff.mp hit).1
    have checked := (all i hi).resolve_left fun absent => absent ((mark hi).mpr seen)
    simpa [getElem!_def,hit,accepts] using checked
  intro all i hi
  by_cases seen : (mask code)[i]? = some true
  · right
    rw [getElem!_pos code i hi]
    cases found : code[i] <;> try rfl
    exact all _ _ _ _ ((mark hi).mp seen) (Array.getElem?_eq_some_iff.mpr ⟨hi,found⟩)
  exact .inl seen

instance : Decidable (EveryVisited code p) :=
  if all : Every code p then .isTrue all.visited else decidable_of_iff _ test_iff

end ViveProofs.Typing.Producer
