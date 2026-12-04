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
  if h : ∀ pair ∈ positions.val, first < pair.1 → pair.1 ≤ last → accepts q ok pair.2 = true then
    .ok ⟨fun i pc at_ => h (i,pc) ((positions.property i pc).mpr at_)⟩
  else .error s!"an operand may change between positions {first} and {last}"

end Vive.Compiler.Correspondence.Frame.Order
