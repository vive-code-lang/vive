-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Value

/-! Discharge a source range or overflow condition only when the
instructions on the actual path established sufficient bounds. This
covers checks omitted by the compiler after branch refinement. -/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference

abbrev Facts := List (Test × Bool)
def Holds (env : Tape) (facts : Facts) := ∀ t ∈ facts, t.1.value env = some t.2

theorem Holds.add (prior : Holds env fs) (given : Test.value t env = some bit) :
    Holds env ((t, bit) :: fs) :=
  List.forall_mem_cons.mpr ⟨given, prior⟩

private def opposite : IR.Cmp → IR.Cmp
  | .le => .lt
  | .lt => .le
  | .eq => .eq

private def Test.flipped (t : Test) := Test.mk (opposite t.cmp) t.rhs t.lhs
private def Test.flipAnswer (t : Test) (b : Bool) := if t.cmp = .eq then b else !b

private theorem Test.flip_value (t : Test) (answer_ : t.flipped.value env = some b) :
    t.value env = some (t.flipAnswer b) := by
  obtain ⟨cmp,x,y⟩ := t
  cases hx : x.word? env <;> cases hy : y.word? env <;> simp [flipped,value,hx,hy] at answer_ ⊢
  cases cmp <;> cases b <;> simp [opposite,IR.Cmp.eval,flipAnswer,UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt] at answer_ ⊢
  all_goals first | omega | exact Eq.symm answer_ | exact Ne.symm answer_

private def Test.exactly (t : Test) (facts : Facts) :=
  match t.lhs, t.rhs with
  | .literal a, .literal b => some (t.cmp.eval a b)
  | _, _ => (facts.lookup t).orElse fun _ => (facts.lookup t.flipped).map t.flipAnswer

private theorem known_fact (valid : Holds env facts) (hit : facts.lookup t = some answer) :
    Test.value t env = some answer := by
  induction facts with
  | nil => contradiction
  | cons head rest ih =>
    obtain ⟨k, b⟩ := head
    obtain ⟨here, tail⟩ := List.forall_mem_cons.mp valid
    by_cases same : t = k
    · subst k
      have : b = answer := by simpa [List.lookup] using hit
      exact this ▸ here
    · have diff : (t == k) = false := by simpa using same
      exact ih tail (by simpa [List.lookup, diff] using hit)

private theorem Test.exactly_sound (valid : Holds env facts) (hit : exactly t facts = some answer) :
    t.value env = some answer := by
  unfold exactly at hit
  split at hit
  · rename_i a b lhs rhs
    simpa [value, lhs, rhs, Atom.word?, Atom.value] using hit
  · cases direct : facts.lookup t with
    | some b => apply known_fact valid; simpa [direct,Option.orElse] using hit
    | none =>
      simp only [direct,Option.orElse,Option.map_eq_some'] at hit
      obtain ⟨b,found,rfl⟩ := hit
      exact t.flip_value (known_fact valid found)


private def Upper (env : Tape) (a : Atom) (u : Nat) :=
  ∃ word, a.value env = some (.word word) ∧ word.toNat ≤ u

private def Limit (facts : Facts) (a : Atom) := {u : Nat // ∀ env, Holds env facts → Upper env a u}

private theorem guarded_upper (test : Test.value ⟨.le, x, .literal m⟩ env = some true) : Upper env x m.toNat := by
  cases e : x.value env <;> simp [Test.value, Atom.word?, e, Atom.value] at test
  rename_i v
  cases v <;> simp [IR.Cmp.eval] at test
  exact ⟨_, e, test⟩

private theorem equal_upper (test : Test.value ⟨.eq, x, .literal m⟩ env = some true) : Upper env x m.toNat := by
  cases e : x.value env <;> simp [Test.value, Atom.word?, e, Atom.value] at test
  rename_i v
  cases v <;> simp [IR.Cmp.eval] at test
  cases test
  exact ⟨_,e,Nat.le_refl _⟩

private def tighter (l r : Option (Limit fs a)) :=
  match l, r with
  | some x, some y => if x.val ≤ y.val then l else r
  | none, _ => r
  | _, none => l

private theorem upperThrough (right : Upper env rhs y) (guard_ : Test.value ⟨.lt,x,rhs⟩ env = some true) :
    Upper env x (y-1) := by
  obtain ⟨w,at_,bound⟩ := right
  cases left : x.value env <;> simp [Test.value,Atom.word?,left,at_] at guard_
  rename_i v
  cases v <;> simp [IR.Cmp.eval] at guard_
  rename_i a
  have less := UInt64.lt_iff_toNat_lt.mp guard_
  exact ⟨a,left,by omega⟩

private def upperFact (facts : Facts) (a : Atom) (through : Bool := true) : Option (Limit facts a) :=
  match facts with
  | [] => none
  | (test, bit) :: tail =>
    let more : (t : Test) → (b : Bool) → Option (Limit ((t, b) :: tail) a) := fun _ _ =>
      (upperFact tail a through).map fun b => ⟨b.val, fun env valid => b.property env (List.forall_mem_cons.mp valid).2⟩
    match test, bit with
    | ⟨.le, lhs, .literal m⟩, true =>
      if same : lhs = a then
        tighter (more ⟨.le, lhs, .literal m⟩ true)
          (some ⟨m.toNat, fun _ valid => same ▸ guarded_upper (List.forall_mem_cons.mp valid).1⟩)
      else more ⟨.le, lhs, .literal m⟩ true
    | ⟨.eq, lhs, .literal m⟩, true =>
      if same : lhs = a then
        some ⟨m.toNat, fun _ valid => same ▸ equal_upper (List.forall_mem_cons.mp valid).1⟩
      else more ⟨.eq, lhs, .literal m⟩ true
    | ⟨.lt,lhs,rhs⟩, true =>
      if same : lhs = a ∧ through then
        let bound := upperFact tail rhs false
        tighter (more ⟨.lt,lhs,rhs⟩ true) (bound.map fun h =>
          ⟨h.val-1,fun env valid => same.1 ▸ upperThrough (h.property env (List.forall_mem_cons.mp valid).2)
            (List.forall_mem_cons.mp valid).1⟩)
      else more ⟨.lt,lhs,rhs⟩ true
    | t, b => more t b

private def ceiling (op : IR.Bin) (x y : Nat) :=
  match op with
  | .add => x+y
  | .band => min x y
  | .mul => x*y
  | .mulHi => x*y / 2^64
  | _ => 2^64 - 1

private theorem eval_le (op : IR.Bin) (u : a.toNat ≤ x) (v : b.toNat ≤ y) :
    (op.eval a b).toNat ≤ ceiling op x y := by
  have universal := UInt64.toNat_lt (op.eval a b)
  cases op <;> simp only [ceiling] <;> try omega
  case add =>
    rw [IR.Bin.eval, UInt64.toNat_add]
    exact Nat.le_trans (Nat.mod_le ..) (Nat.add_le_add u v)
  case mul =>
    rw [IR.Bin.eval, UInt64.toNat_mul]
    exact Nat.le_trans (Nat.mod_le ..) (Nat.mul_le_mul u v)
  case band =>
    have := Nat.and_le_left (n := a.toNat) (m := b.toNat)
    have := Nat.and_le_right (n := a.toNat) (m := b.toNat)
    rw [IR.Bin.eval,UInt64.toNat_and]
    omega
  case mulHi =>
    change a.toNat*b.toNat / 2^64 % 2^64 ≤ _
    have := Nat.mul_le_mul u v
    omega

private theorem Upper.binary (a : Upper env lhs x) (b : Upper env rhs y) :
    Upper env (.binary op lhs rhs) (ceiling op x y) := by
  obtain ⟨_, src, u⟩ := a
  obtain ⟨_, dst, v⟩ := b
  exact ⟨_, (Atom.apply_value ..).symm.trans (Atom.binary_value src dst), eval_le op u v⟩

private theorem Upper.sub (left : Upper env x hi) (order : Test.value ⟨.le, y, x⟩ env = some true) :
    Upper env (.binary .sub x y) hi := by
  obtain ⟨a, input, bound⟩ := left
  cases v : y.value env <;> simp [Test.value, Atom.word?, input, v, IR.Cmp.eval] at order
  rename_i item
  cases item <;> simp at order
  rename_i b
  refine ⟨a-b, by simp [Atom.value, input, v, IR.Bin.eval], ?_⟩
  rw [UInt64.toNat_sub_of_le a b order]
  omega

private def divisionLimit (rem : Bool) (x : Nat) (d : UInt64) :=
  if rem then d.toNat-1 else x/d.toNat

private theorem Upper.division {d : UInt64} (read : Upper env lhs x) (nonzero : d ≠ 0) :
    Upper env (.division rem lhs (.literal d)) (divisionLimit rem x d) := by
  obtain ⟨a,known,bound⟩ := read
  have positive : d.toNat > 0 := Nat.pos_of_ne_zero (fun eq => nonzero (UInt64.toNat_inj.mp eq))
  refine ⟨if rem then a%d else a/d,by simp [Atom.value,known,nonzero],?_⟩
  cases rem <;> simp only [divisionLimit,Bool.false_eq_true,if_false,if_true]
  · rw [UInt64.toNat_div]
    apply (Nat.le_div_iff_mul_le positive).mpr
    exact Nat.le_trans (Nat.div_mul_le_self ..) bound
  · rw [UInt64.toNat_mod]
    exact Nat.le_sub_one_of_lt (Nat.mod_lt _ positive)

private def upper (facts : Facts) (a : Atom) : Option (Limit facts a) :=
  tighter (upperFact facts a) <| match a with
    | .literal w => some ⟨w.toNat, fun _ _ => ⟨w, rfl, Nat.le_refl _⟩⟩
    | .division rem lhs (.literal d) => do
      let x ← upper facts lhs
      if ok : d ≠ 0 then return ⟨divisionLimit rem x.val d, fun env valid => (x.property env valid).division ok⟩
      else none
    | .binary .sub lhs rhs => do
      let x ← upper facts lhs
      if h : Test.exactly ⟨.le, rhs, lhs⟩ facts = some true then
        return ⟨x.val, fun env valid => (x.property env valid).sub (Test.exactly_sound valid h)⟩
      else none
    | .binary op lhs rhs => do
      let x ← upper facts lhs
      let y ← upper facts rhs
      return ⟨ceiling op x.val y.val, fun env valid => (x.property env valid).binary (y.property env valid)⟩
    | _ => none

private theorem Upper.le (u : Upper env a x) (fit : x ≤ n.toNat) :
    Test.value ⟨.le, a, .literal n⟩ env = some true := by
  obtain ⟨w, value, h⟩ := u
  have ok : w ≤ n := UInt64.le_iff_toNat_le.mpr (Nat.le_trans h fit)
  simp [Test.value, Atom.word?, value, Atom.value, IR.Cmp.eval, ok]

private theorem Upper.eq_zero (u : Upper env a 0) : Test.value ⟨.eq, a, .literal 0⟩ env = some true := by
  obtain ⟨w, value, h⟩ := u
  have ok : w = 0 := UInt64.toNat_inj.mp (Nat.eq_zero_of_le_zero h)
  simp [Test.value, Atom.word?, value, Atom.value, IR.Cmp.eval, ok]

private theorem Upper.add (left : Upper env a x) (right : Upper env b y) (fit : x+y < 2^64) :
    Test.value ⟨.le, a, .binary .add a b⟩ env = some true := by
  obtain ⟨u, src, _⟩ := left
  obtain ⟨v, dst, _⟩ := right
  have h : u ≤ u+v := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  simp [Test.value, Atom.word?, src, dst, Atom.value, IR.Bin.eval, IR.Cmp.eval, h]

private def Implied (fs : Facts) (t : Test) := ∀ env, Holds env fs → t.value env = some true

private def implied (fs : Facts) : (t : Test) → Option (PLift (Implied fs t))
  | ⟨.le, a, .literal m⟩ => do
    let u ← upper fs a
    if fit : u.val ≤ m.toNat then return ⟨fun env valid => (u.property env valid).le fit⟩ else none
  | ⟨.eq, a, .literal m⟩ => do
    let u ← upper fs a
    if fit : m = 0 ∧ u.val = 0 then
      return ⟨fun env valid => by rw [fit.1]; exact Upper.eq_zero (fit.2 ▸ u.property env valid)⟩
    else none
  | ⟨.le, a, .binary .add b c⟩ => do
    let x ← upper fs b
    let y ← upper fs c
    if fit : a = b ∧ x.val + y.val < 2^64 then
      return ⟨fun env valid => by rw [fit.1]; exact (x.property env valid).add (y.property env valid) fit.2⟩
    else none
  | _ => none

private theorem Upper.not_lt (left : Upper env a x) (fit : x ≤ n.toNat) :
    Test.value ⟨.lt, .literal n, a⟩ env = some false := by
  obtain ⟨w, value, h⟩ := left
  have no : ¬ n < w := by rw [UInt64.lt_iff_toNat_lt]; omega
  simp [Test.value, Atom.word?, value, Atom.value, IR.Cmp.eval, no]

/-- Discriminants are exclusive even when the source tests its arms
in a different order from the physical carrier. -/
private theorem mismatch (found : Test.value ⟨.eq,a,.literal k⟩ env = some true) (other : k ≠ n) :
    Test.value ⟨.eq,a,.literal n⟩ env = some false := by
  cases value : a.word? env <;> simp [Test.value, value, IR.Cmp.eval] at found ⊢
  simp [Atom.word?,Atom.value] at found ⊢
  rw [found]
  exact other

private def otherTag (facts : Facts) (a : Atom) (n : UInt64) :=
  facts.findSome? fun
    | (⟨.eq,b,.literal k⟩,true) => if a == b && k != n then some k else none
    | _ => none

private def excluded (fs : Facts) : (t : Test) → Option (PLift (∀ env, Holds env fs → t.value env = some false))
  | ⟨.eq,a,.literal n⟩ => do
    let k ← otherTag fs a n
    if hit : k ≠ n ∧ fs.lookup (Test.mk .eq a (.literal k)) = some true then
      return ⟨fun _ ok => mismatch (known_fact ok hit.2) hit.1⟩ else none
  | ⟨.lt, .literal n, a⟩ => do
    let lim ← upper fs a
    if atEnd : lim.val ≤ n.toNat then return ⟨fun env valid => (lim.property env valid).not_lt atEnd⟩ else none
  | _ => none

def Test.known (t : Test) (facts : Facts) : Option Bool :=
  (t.exactly facts).orElse fun _ =>
    match implied facts t with
    | some _ => some true
    | none => (excluded facts t).map fun _ => false

theorem Test.known_sound (valid : Holds env facts) (hit : known t facts = some answer) :
    t.value env = some answer := by
  cases exact_ : t.exactly facts with
  | some b => exact exactly_sound valid (by simpa [known, Option.orElse, exact_] using hit)
  | none =>
    cases found : implied facts t with
    | none =>
      cases exclude : excluded facts t with
      | none => simp [known, Option.orElse, exact_, found, exclude] at hit
      | some proof =>
        have no : false = answer := by simpa [known, Option.orElse, exact_, found, exclude] using hit
        rw [← no]
        exact proof.down env valid
    | some proof =>
      have yes : true = answer := by simpa [known, Option.orElse, exact_, found] using hit
      rw [← yes]
      exact proof.down env valid

end Vive.Compiler.Correspondence.Marked
