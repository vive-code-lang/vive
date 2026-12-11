-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Segments

/-! Check a condition on the physical instructions inside a
    lexical interval, including operations inserted by the compiler. -/
namespace Vive.Compiler.Correspondence.Frame.Order
open Core

/-- A value established at the first position must survive each
    subsequent position through the last. -/
def Between (first last : Nat) (P : Nat → Prop) := ∀ i, first < i → i ≤ last → P i

@[inline] instance [DecidablePred P] : Decidable (Between first last P) :=
  decidable_of_iff (∀ offset : Fin (last-first), P (last-offset.val)) (by
    constructor
    · intro all i lo hi
      simpa only [Nat.sub_sub_self hi] using all ⟨last-i,by omega⟩
    · intro all offset
      exact all _ (by omega) (by omega))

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
  if h : Between first last (fun i => ∀ pc ∈ positions.lookup i, accepts q ok pc = true) then
    .ok ⟨fun i pc seen lo hi => h i lo hi pc ((positions.reached i pc).mpr seen)⟩
  else .error s!"an operand may change between positions {first} and {last}"

end Vive.Compiler.Correspondence.Frame.Order
