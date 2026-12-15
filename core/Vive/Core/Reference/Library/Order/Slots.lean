-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Order.Phase

/-! The range-checked ABI keeps the original argument words.
    Comparisons may use biased temporaries. Min and max return
    a selected original word, and a failed guard writes no result. -/
namespace Vive.Core.Reference.Library.Order

open Adapter
variable {q : Operation} {d : Domain}
inductive Mark where | raw (i : ArgName) | biased (i : ArgName)
  deriving DecidableEq
def Mark.arg : Mark → ArgName | .raw i | .biased i => i
def rank (d : Domain) (i : ArgName) := if d.isSigned then Mark.biased i else .raw i
abbrev Slot := Symbol Mark Unit
def reg (i : ArgName) : Slot := .word (.ref (.raw i))
def lit (b : Bool) : Slot := .word (.lit (flag b))
def env (s : Case q d) (x : Input s) : Env Mark Unit where
  scalar
    | .raw i => x.val.arg i
    | .biased i => x.val.arg i ^^^ sign
  object _ := .word 0
  policy := x.val.policy
  memory _ := x.val.mem

theorem keyOf (s : Case q d) (x : Input s) (i) : (env s x).scalar (rank d i) = d.rank (x.val.arg i) := by
  unfold rank Domain.rank key; split <;> rfl

def choice (a b : Bool) : Operation → Slot
  | .min rev | .max rev => if a != rev then reg .x else reg .y
  | .same | .less => lit a
  | .within => lit (a && b)
def output (q : Operation) : Route → Slot | .reject .. => .vacant | .pass a b => choice a b q
def args (q : Operation) (res : Slot) := inputs q (reg .x) (reg .y) (reg .z) res
def pattern (q : Operation) (t : Route) : Pattern Mark Unit := ⟨args q .vacant,t.good,args q (output q t),0⟩

private theorem chosen (s : Case q d) (x : Input s) (v : Operation) :
    (env s x).value (choice (test v d x.val) (upper d x.val) v) = word (answer v d x.val) := by
  cases v <;> simp only [choice,answer]
  all_goals first | rfl | split <;> rfl

private theorem rendered (s : Case q d) (x : Input s) (op : Operation) (slot : Slot) :
    (env s x).slots (args op slot) = inputs op (word x.val.x) (word x.val.y) (word x.val.z) ((env s x).value slot) := by
  unfold args inputs; split <;> rfl

theorem describes (s : Case q d) (x : Input s) : (pattern q s.val).eval (env s x) = spec q d x.val := by
  have h := path s x
  unfold pattern Pattern.eval spec frame
  simp only [rendered]
  cases t : s.val
  · rw [t] at h
    obtain ⟨ok,a,b⟩ := h
    simp only [Route.good,output,decide_eq_true ok,if_pos ok,←a,←b,chosen]
    rfl
  · rw [t] at h
    simp only [Route.good,output,decide_eq_false h.denied,if_neg h.denied]
    rfl

end Vive.Core.Reference.Library.Order
