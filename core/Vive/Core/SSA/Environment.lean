-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Names
import Std.Data.TreeMap.Lemmas

namespace Vive.Core.SSA

/-- Sparse constants at a program point. An update copies one search path
    and shares the other bindings with the predecessor's snapshot. -/
abbrev Environment := Std.TreeMap Value UInt64

namespace Environment

-- The derived order compares constructor tags, then their fields. This
-- proof view gives ordered lookups the same key equality as SSA names.
private def fields : Value → Nat × Nat × Nat × Bool × UInt64
  | .input i => (0, i, 0, false, 0)
  | .result pc i side => (1, pc, i, side, 0)
  | .param pc i => (2, pc, i, false, 0)
  | .literal n => (3, 0, 0, false, n)
  | .boolean side => (4, 0, 0, side, 0)
  | .vacant => (5, 0, 0, false, 0)

private theorem fields_cmp : (compare : Value → Value → Ordering) = compareOn fields := by
  funext a b
  cases a <;> cases b <;> try rfl
  rename_i n m
  change (compare n m).then .eq = compare n m
  cases compare n m <;> rfl

instance : Std.TransOrd Value := by
  unfold Std.TransOrd
  rw [fields_cmp]
  infer_instance

instance : Std.LawfulEqOrd Value where
  eq_of_compare {a b} h := by
    rw [fields_cmp] at h
    have eq : fields a = fields b := Std.LawfulEqCmp.eq_of_compare h
    cases a <;> cases b <;> simp_all [fields]

-- A repeated transfer reconstructs just the edited paths. Compare those
-- paths and skip shared subtrees when checking a worklist solution.
private abbrev Node := Std.DTreeMap.Internal.Impl Value (fun _ => UInt64)

private def sameNodes (a b : Node) : Decidable (a = b) :=
  withPtrEqDecEq a b fun _ =>
    match a,b with
    | .leaf,.leaf => isTrue rfl
    | .leaf,.inner .. | .inner ..,.leaf => isFalse (by intro impossible; cases impossible)
    | .inner s k v l r,.inner t i w x y =>
      letI := sameNodes l x
      letI := sameNodes r y
      decidable_of_iff (s = t ∧ k = i ∧ v = w ∧ l = x ∧ r = y) (by simp)

instance : DecidableEq Environment := fun a b =>
  letI := sameNodes a.inner.inner b.inner.inner
  decidable_of_iff (a.inner.inner = b.inner.inner) (by
    rcases a with ⟨a,_⟩
    rcases b with ⟨b,_⟩
    simp)

def read (env : Environment) : Value → Option UInt64
  | .literal n => some n
  | .vacant | .boolean _ => none
  | v => env[v]?

@[inline] def assign (env : Environment) (dst : Value) : Option UInt64 → Environment
  | some n => env.insert dst n
  | none => if env.contains dst then env.erase dst else env

theorem get_assign (env : Environment) (dst v : Value) (n : Option UInt64) :
    (env.assign dst n)[v]? = if dst == v then n else env[v]? := by
  cases n with
  | some n => simp [assign,Std.TreeMap.getElem?_insert]
  | none =>
    cases hit : env.contains dst
    · have missing : env[dst]? = none := Std.TreeMap.getElem?_eq_none_of_contains_eq_false hit
      by_cases h : dst = v
      · subst v; simp [assign,hit,missing]
      · simp [assign,hit,h]
    · simp [assign,hit,Std.TreeMap.getElem?_erase]

/-- On a tie keep the stored tree unless a binding disagrees. Equal maps
    with different shapes thus stabilize at exactly the stored snapshot. -/
def meet (a b : Environment) : Environment :=
  let (small,large) := if a.size ≤ b.size then (a,b) else (b,a)
  if small.isEmpty then small else
    small.foldl (fun out v n => if large[v]? == some n then out else out.erase v) small

end Environment
end Vive.Core.SSA
