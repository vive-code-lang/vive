-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Certificate

namespace Vive.Core.Optimizer.Elision

private theorem absent (free : g.Untouched [d]) : Form.coeff g (.word d) = 0 := by
  have gone : g.terms.lookup (.word d) = none := by
    apply List.lookup_eq_none_iff.mpr
    intro t hit
    simp only [bne_iff_ne]
    intro eq
    have := free t hit
    simp [←eq,Variable.slot] at this
  simp [Form.coeff,gone]

private theorem no_factors (r : Rule) (after : r.after.terms = [(.word d,k)]) (free : g.Untouched [d]) :
    r.factors g [] = [] := by
  unfold Rule.factors
  simp [after,absent free]
  split <;> simp [after] <;> rfl

private theorem lo_factors (free : g.Untouched [d]) :
    (Rule.lo (.word d) rhs needs).factors g [] = [] := no_factors _ rfl free

private theorem hi_factors (free : g.Untouched [d]) (nz : 0 < scale) :
    (Rule.hi (.word d) rhs needs scale).factors g [] = [] := by
  apply no_factors _ (k:=-(scale:Int)) _ free
  simp [Rule.hi,Form.plus,show (scale:Int) ≠ 0 by omega,Form.literal,Form.term,Terms.add,Terms.insert]

theorem Edge.assignment_alternatives (target : assignment? op = some d) (free : g.Untouched [d]) :
    (Edge.ofOp len inputs op ok).alternatives g [] = [[g]] := by
  have changed : Elision.writes inputs op ok = some [d] := by
    unfold assignment? at target
    split at target <;> cases target <;> rfl
  simp only [Edge.alternatives,Edge.ofOp,Edge.rules_mk,changed,if_pos free]
  unfold assignment? at target
  split at target <;> cases target
  all_goals by_cases fit : d < len <;> simp [Rule.instruction,fit,lo_factors free,hi_factors free]
  rename_i fn a b
  cases fn <;> simp [Rule.arithmetic,Rule.add,lo_factors free,hi_factors free]
  all_goals cases a <;> cases b <;> simp [Rule.mul,Rule.add,lo_factors free,hi_factors free,Nat.pow_pos]

/-- A jump or an assignment with no applicable multiplier can
    forward an untouched goal without forcing the arithmetic rules. -/
@[inline] def choices (ins : Instr) (edge : Thunk Edge) (g : Form) (hints : List Nat) : List Row :=
  let skip : Bool := match ins with
    | .jump _ => true
    | .step op .. => hints.isEmpty && (assignment? op).any (fun d => g.terms.all (fun t => t.1.slot != d))
    | _ => false
  if skip then [[g]] else edge.get.alternatives g hints

theorem choices_eq {ins : Instr} {edge : Thunk Edge} (found : (pc,edge) ∈ searchEdges len inputs ins) :
    choices ins edge g hs = edge.get.alternatives g hs := by
  cases ins <;> try rfl
  case jump dst =>
    simp only [searchEdges,List.mem_singleton,Prod.mk.injEq] at found
    rw [found.2]
    change [[g]] = if g.Untouched [] then [[g]] else []
    simp [Form.Untouched,Terms.Untouched]
  rename_i op y n
  unfold choices
  dsimp only
  split
  · rename_i skip
    simp only [Bool.and_eq_true,List.isEmpty_iff] at skip
    obtain ⟨rfl, free⟩ := skip
    cases h : assignment? op <;> simp [h,List.all_eq_true] at free
    rename_i d
    have untouched : g.Untouched [d] := by simpa [Form.Untouched,Terms.Untouched] using free
    have seen : (pc,edge.get) ∈ edges len inputs (.step op y n) :=
      mem_searchEdges.mp (List.mem_map.mpr ⟨(pc,edge),found,rfl⟩)
    change (pc,edge.get) ∈ [(y,Edge.ofOp len inputs op true),(n,Edge.ofOp len inputs op false)] at seen
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at seen
    rcases seen with ⟨_,eq⟩ | ⟨_,eq⟩ <;> rw [eq,Edge.assignment_alternatives h untouched]
  · rfl

end Vive.Core.Optimizer.Elision
