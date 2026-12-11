-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Segments

/-! Check a condition on the physical instructions inside a
    lexical interval, including operations inserted by the compiler. -/
namespace Vive.Compiler.Correspondence.Frame.Order
open Core

private def accepts (q : CheckedProc) (ok : Op → Bool) (pc : Nat) := match q.code[pc]? with
  | some (.step op ..) => ok op
  | _ => true

def Throughout (p : Program) (q : CheckedProc) (first last : Nat) (ok : Op → Bool) :=
  ∀ i pc, Reached p q i pc → first < i → i ≤ last → accepts q ok pc = true

theorem Throughout.preserves {p : Program} {q : CheckedProc} {ok : Op → Bool} (all : Throughout p q first last ok)
    (at_ : Reached p q i pc) (lo : first < i) (hi : i ≤ last) (op : q.code[pc]? = some (.step a y n)) : ok a = true := by
  simpa only [accepts,op] using all i pc at_ lo hi

def throughout (positions : Positions p q) (first last : Nat) (ok : Op → Bool) :
    Result (PLift (Throughout p q first last ok)) :=
  if h : ∀ offset : Fin (last - first), ∀ pc ∈ positions.lookup (last - offset.val), accepts q ok pc = true then
    .ok ⟨by
      intro i pc seen lo hi
      have at_ := h ⟨last - i,by omega⟩
      simp only [Nat.sub_sub_self hi] at at_
      exact at_ pc ((positions.reached i pc).mpr seen)⟩
  else .error s!"an operand may change between positions {first} and {last}"

end Vive.Compiler.Correspondence.Frame.Order
