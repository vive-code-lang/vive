-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Order.Phase
import Vive.Core.Reference.Library.Adapter.Structure

/-! Input symbols retain the declared representation even when copied into a
    record. Predicates use word results and extrema keep an input value. -/
namespace Vive.Core.Reference.Library.Order

open Adapter
variable {q : Operation} {d : Domain}
inductive Mark where | raw (i : ArgName) | biased (i : ArgName)
  deriving DecidableEq
def Mark.arg : Mark → ArgName | .raw i | .biased i => i
def rank (d : Domain) (i : ArgName) := if d.isSigned then Mark.biased i else .raw i
abbrev Slot := Symbol Mark (Payload Mark ArgName)
def reg (d : Domain) (i : ArgName) : Slot :=
  if d.narrow.isSome then .object (.atom i) else .word (.ref (.raw i))
def lit (b : Bool) : Slot := .word (.lit (flag b))
def base (s : Case q d) (x : Input s) : Env Mark ArgName where
  scalar
    | .raw i => x.request.arg i
    | .biased i => x.request.arg i ^^^ sign
  object i := d.value (x.request.arg i)
  policy := x.request.policy
  memory _ := x.request.mem
abbrev env (s : Case q d) := World.structured (base s)
theorem keyOf (s : Case q d) (x : Input s) (i) : (env s x).scalar (rank d i) = d.rank (x.request.arg i) := by
  unfold rank Domain.rank key; split <;> rfl

def choice (d : Domain) (a b : Bool) : Operation → Slot
  | .min rev | .max rev => if a != rev then reg d .x else reg d .y
  | .same | .less => lit a
  | .within => lit (a && b)
def output (q : Operation) (d : Domain) : Route → Slot
  | .reject .. => .vacant | .pass a b => choice d a b q
def args (q : Operation) (d : Domain) (res : Slot) := inputs q (reg d .x) (reg d .y) (reg d .z) res
def pattern (q : Operation) (d : Domain) (t : Route) : Pattern Mark (Payload Mark ArgName) :=
  ⟨args q d .vacant,t.good,args q d (output q d t),0⟩

private theorem reads (s : Case q d) (x : Input s) (i : ArgName) :
    (env s x).value (reg d i) = some (d.value (x.request.arg i)) := by
  unfold reg; split
  · rfl
  · rename_i h; simp [Domain.value,Option.not_isSome_iff_eq_none.mp h]; rfl

private theorem chosen (s : Case q d) (x : Input s) (v : Operation) :
    (env s x).value (choice d (test v d x.request) (upper v d x.request) v) =
      some ((if v.boolean then Value.word else d.value) (answer v d x.request)) := by
  cases v <;> simp only [choice,answer,Operation.boolean,Bool.false_eq_true,↓reduceIte]
  all_goals first | rfl | split <;> exact reads _ _ _

private theorem rendered (s : Case q d) (x : Input s) (op : Operation) (slot : Slot) :
    (env s x).slots (args op d slot) = frame op d x.request ((env s x).value slot) := by
  unfold frame
  have hx := reads s x .x
  have hy := reads s x .y
  have hz := reads s x .z
  simp only [Request.arg] at hx hy hz
  rw [←hx,←hy,←hz]
  unfold args inputs; split <;> rfl

theorem describes (s : Case q d) (x : Input s) : (pattern q d s.val).eval (env s x) = spec q d x.request := by
  have h := path s x
  unfold pattern Pattern.eval spec
  simp only [rendered]
  cases t : s.val
  · rw [t] at h
    obtain ⟨ok,a,b⟩ := h
    simp only [Route.good,output,decide_eq_true ok,if_pos ok,←a,←b,chosen]
    rfl
  · rw [t] at h
    simp only [Route.good,output,decide_eq_false h,if_neg h]
    rfl

end Vive.Core.Reference.Library.Order
