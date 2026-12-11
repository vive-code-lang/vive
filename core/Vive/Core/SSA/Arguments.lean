-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.IR

namespace Vive.Core.SSA

def Graph.edgeArguments (g : Graph) (edge : Edge) : List (Value × Value) := Id.run do
  let dst ← match edge with
    | .entry => pure 0
    | .from pc exit =>
      let some ins := g.frame[pc]? | return []
      let some target := (successors ins).find? (·.2 == exit) | return []
      pure target.1
  let params := g.parametersAt[dst]?.getD []
  if let first :: _ := params then
    if !first.edges.contains edge then return []
  return params.map fun p => (p.value,p.onEdge edge)

abbrev Environment := Std.HashMap Value UInt64

def Environment.read (env : Environment) : Value → Option UInt64
  | .literal n => some n
  | .vacant | .boolean _ => none
  | v => env[v]?

private def assign (env : Environment) (dst : Value) : Option UInt64 → Environment
  | some n => env.insert dst n
  | none => env.erase dst

/-- A block receives all its arguments from the predecessor's snapshot. A
    cycle of parameter assignments therefore needs no sequential interpretation. -/
def assignArguments (before : Environment) (moves : List (Value × Value)) : Environment :=
  moves.foldr (fun (dst,src) out => assign out dst (before.read src)) before

@[inline] def Graph.enter (g : Graph) (edge : Edge) (before : Environment) :=
  assignArguments before (g.edgeArguments edge)

/-- Looking up any destination after a parallel transfer gives the value
    of its source *before* the transfer, including cyclic loop arguments. -/
theorem assignArguments_read (before : Environment) (moves : List (Value × Value)) (v : Value) :
    (assignArguments before moves)[v]? =
      (moves.lookup v).elim before[v]? (Environment.read before) := by
  induction moves with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨dst,src⟩ := pair
    change (assign (assignArguments before rest) dst (before.read src))[v]? = _
    by_cases h : dst = v
    · subst dst
      cases found : before.read src <;> simp [assign, List.lookup, found]
    · have dv := beq_eq_false_iff_ne.mpr h
      have vd := beq_eq_false_iff_ne.mpr (Ne.symm h)
      cases found : before.read src <;>
        simp [assign, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase, List.lookup, found, dv, vd, ih]

end Vive.Core.SSA
