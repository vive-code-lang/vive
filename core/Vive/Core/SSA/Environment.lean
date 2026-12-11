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

/-- Test whether extending a tree left every old binding in place. Unchanged
    branches share storage. Rotations can make this test inconclusive. -/
private def preserved (a b : Node) : Bool :=
  if a.size == b.size then @decide _ (sameNodes a b) else
    match a,b with
    | .leaf,_ => true
    | .inner _ k v l r, .inner _ i w x y =>
      k == i && v == w && preserved l x && preserved r y
    | _,_ => false

private abbrev lookup (a : Node) (k : Value) := Std.DTreeMap.Internal.Impl.Const.get? a k

private theorem preserved_lookup (a b : Node) (ok : preserved a b)
    (q : Value) (n : UInt64) (hit : lookup a q = some n) : lookup b q = some n := by
  induction a generalizing b with
  | leaf => cases hit
  | inner s k v l r il ir =>
    rw [preserved.eq_def] at ok
    split at ok
    · letI : DecidableEq Node := sameNodes
      rwa [←of_decide_eq_true ok]
    cases b with
    | leaf => contradiction
    | inner t i w x y =>
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨⟨⟨rfl,rfl⟩,hl⟩,hr⟩ := ok
      simp only [lookup,Std.DTreeMap.Internal.Impl.Const.get?] at hit ⊢
      cases h : compare q k <;> simp only [h] at hit ⊢
      · exact il x hl hit
      · exact hit
      · exact ir y hr hit

private def common (a b : Environment) : Environment :=
  a.foldl (fun out v n => if b[v]? == some n then out else out.erase v) a

private theorem common_self (a b : Environment)
    (all : ∀ (v : Value) (n : UInt64), a[v]? = some n → b[v]? = some n) : common a b = a := by
  rw [common,Std.TreeMap.foldl_eq_foldl_toList]
  generalize he : a.toList = xs
  have ha : ∀ (x : Value × UInt64), x ∈ xs → b[x.1]? = some x.2 := by
    rintro ⟨i,n⟩ h
    exact all i n (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (he ▸ h))
  clear he
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.foldl_cons,ha p (.head _),beq_self_eq_true,if_true]
    exact ih (fun x h => ha x (.tail _ h))

private def commonShared (a b : Environment) :=
  if a.size != b.size && preserved a.inner.inner b.inner.inner then a else common a b

@[csimp] private theorem common_eq_shared : common = commonShared := by
  funext a b
  unfold commonShared
  split
  · rename_i ok
    simp only [Bool.and_eq_true] at ok
    exact common_self a b (preserved_lookup _ _ ok.2)
  · rfl

/-- On a tie keep the stored tree unless a binding disagrees. Equal maps
    with different shapes thus stabilize at exactly the stored snapshot. -/
def meet (a b : Environment) : Environment :=
  let (small,large) := if a.size ≤ b.size then (a,b) else (b,a)
  if small.isEmpty then small else common small large

end Environment
end Vive.Core.SSA
