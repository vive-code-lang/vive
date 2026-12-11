-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Allocation
import Vive.Core.IR.Retract
import Std.Data.TreeMap.Lemmas

/-! Published bindings and value rows identify how SSA translated
    source operands. An alternative home must satisfy the supplied
    predicate whenever the binding or value row leaves its identity
    ambiguous. The strict case recovers the original instruction. -/
namespace Vive.Core.SSA

private abbrev Row := Std.TreeMap Nat Value

private def inputHome (v : Value) (i : Nat) : Bool :=
  match v with
  | .input j => i == j
  | _ => true

private def uniqueHome (row : Row) (v : Value) (i : Nat) :=
  v != .vacant && inputHome v i && row.all fun j stored => stored != v || i == j

/-- A successful tree scan covers the entry at every occupied home. -/
private theorem all_at {row : Row} {test : Nat → Value → Bool}
    (ok : row.all test) (hit : row[j]? = some v) : test j v := by
  change Std.DTreeMap.Const.get? row.inner j = some v at hit
  rw [Std.DTreeMap.Const.get?_eq_get?] at hit
  have member := Std.DTreeMap.mem_toList_iff_get?_eq_some.mpr hit
  unfold Std.TreeMap.all Std.DTreeMap.all at ok
  rw [Std.DTreeMap.forIn_eq_forIn_toList] at ok
  generalize row.inner.toList = xs at member ok
  induction xs with
  | nil => contradiction
  | cons pair xs ih =>
    obtain ⟨i,x⟩ := pair
    rw [List.forIn_cons] at ok
    cases pass : test i x <;> simp [pass,Id.run] at ok
    rcases List.mem_cons.mp member with here | there
    · cases here; exact pass
    · exact ih there ok

private theorem unique (h : uniqueHome row (keyAt fixed row j) i) : i = j := by
  unfold keyAt valueIn at h
  split at h
  · simp only [Option.getD_some,uniqueHome,Bool.and_eq_true,inputHome,beq_iff_eq] at h
    exact h.1.2
  cases at_ : row[j]? with
  | none => simp [uniqueHome,at_] at h
  | some v =>
    simp only [uniqueHome,at_,Option.getD_some,Bool.and_eq_true] at h
    simpa using all_at h.2 at_

private def slot (site : Site) (allow : Nat → Bool) (role : IR.Role) (b : Binding) : Option Nat :=
  let dst := site.lowerBinding role b
  if dst == b.home || allow dst then some dst else none

private def word (site : Site) (row : Row) (allow : Nat → Bool) (w : Word) : Option Arg :=
  match w with
  | .use v =>
    let i := site.homeOf v
    if uniqueHome row v i || allow i then some (.reg i) else none
  | _ => some (site.lowerWord w)

private theorem actual_slot (h : slot site allow r b = some j) : j = site.lowerBinding r b := by
  dsimp only [slot] at h
  split at h <;> first | exact Option.some.inj h.symm | contradiction

private theorem actual_word (h : word site row allow a = some v) : v = site.lowerWord a := by
  cases a <;> try exact Option.some.inj h.symm
  simp only [word] at h
  split at h <;> first | exact Option.some.inj h.symm | contradiction

def preservesWith (row : Row) (a b : Nat → Bool) (site : Site) : Bool :=
  match site.instruction with
  | .step op .. => (op.traverse (slot site a) (word site row b)).isSome
  | _ => true

def allows (g : Graph) (pc : Nat) (a b : Nat → Bool) := g.sites[pc]?.all (preservesWith g.values[pc]! a b)

def preserves (row : Row) := preservesWith row (fun _ => false) (fun _ => false)
def original (g : Graph) (pc : Nat) := allows g pc (fun _ => false) (fun _ => false)

def Lands (permit : Nat → Bool) (f : Nat → Nat) := ∀ i, f i = i ∨ permit (f i)

private def move (permit : Nat → Bool) (dst : Nat → Nat) (i : Nat) := if permit (dst i) then dst i else i

private theorem landed (permit : Nat → Bool) (dst : Nat → Nat) : Lands permit (move permit dst) := by
  intro i
  unfold move
  split <;> first | exact .inr (by assumption) | exact .inl rfl

private theorem moved (h : dst i = i ∨ permit (dst i)) : dst i = move permit dst i := by
  unfold move
  split <;> first | rfl | exact h.resolve_right (by assumption)

private def project (site : Site) (s : IR.Role → Nat → Binding) (fixed : Array Bool) (row : Row) (live : Naming)
    (a b : Nat → Bool) : ReadMap :=
  ⟨move a (fun i => site.lowerBinding .read (s .read i)),
    move b (fun i => if live i (keyAt fixed row i) then site.homeOf (keyAt fixed row i) else i)⟩

private theorem mapped_slot {s : IR.Role → Nat → Binding} (home : ∀ role i, (s role i).home = i)
    (ok : slot site a role (s role i) = some j) : j = (project site s fixed row live a b).operand role i := by
  rw [actual_slot ok]
  cases role <;> try exact home _ _
  apply moved (i:=i) (permit:=a) (dst:=fun k => site.lowerBinding .read (s .read k))
  dsimp only [slot] at ok
  split at ok <;> try contradiction
  rename_i valid
  simp only [Bool.or_eq_true,beq_iff_eq,home] at valid
  exact valid

private theorem mapped_word {s : IR.Role → Nat → Binding} (ok : word site row b (bindWord fixed row live x) = some w) :
    w = (project site s fixed row live a b).argument x := by
  rw [actual_word ok]
  cases x with
  | lit v => rfl
  | reg i =>
    cases h : live i (keyAt fixed row i)
    · simp [bindWord,Site.lowerWord,project,ReadMap.argument,move,h]
    simp only [bindWord,h,if_true,word] at ok
    split at ok <;> try contradiction
    rename_i valid
    let dst := fun j => site.homeOf (keyAt fixed row j)
    have ready : dst i = i ∨ b (dst i) := (Bool.or_eq_true_iff.mp valid).imp_left unique
    simpa [bindWord,Site.lowerWord,project,ReadMap.argument,move,h,dst] using congrArg (fun k => (.reg k : Arg)) (moved ready)

/-- Recover the original instruction up to a mapping of value
    reads to the expressly permitted homes. -/
theorem Encodes.projection (enc : Encodes g code) (keep : allows g pc a b)
    (hit : code[pc]? = some (.step op y n)) :
    ∃ r : ReadMap, Lands a r.slot ∧ Lands b r.word ∧ g.frame[pc]? = some (.step (r.operation op) y n) := by
  obtain ⟨site,s,live,at_,same,bound⟩ := enc pc op y n hit
  simp only [allows,at_,Option.all_some,preservesWith,bound] at keep
  obtain ⟨out,done⟩ := Option.isSome_iff_exists.mp keep
  have current := Operation.traverse_eq_map _ (fun _ _ _ h => actual_slot h) (fun _ _ h => actual_word h) done
  rw [Operation.traverse_map] at done
  let r := project site s g.fixedInputs g.values[pc]! live a b
  have prior : out = r.operation op := Operation.traverse_eq_map op (s':=r.operand) (w':=r.argument)
    (fun _ _ _ h => mapped_slot same h) (fun _ _ h => mapped_word h) done
  refine ⟨r,landed _ _,landed _ _,?_⟩
  rw [g.frame_eq,Array.getElem?_map,at_]
  simp only [Option.map,Site.lower,bound,←current,prior]

theorem Lands.identity (h : Lands (fun _ => false) f) : f = id :=
  funext fun i => (h i).resolve_right Bool.noConfusion

/-- Check only the correspondence of operands to their original
    homes. This is independent of the stored liveness masks. -/
theorem Encodes.step (enc : Encodes g code) (keep : original g pc)
    (hit : code[pc]? = some (.step op y n)) : g.frame[pc]? = some (.step op y n) := by
  obtain ⟨r,slots,words,found⟩ := enc.projection keep hit
  have a : r.operand = fun _ => id := by funext role i; cases role <;> simp [ReadMap.operand,slots.identity]
  have b : r.argument = id := by funext v; cases v <;> simp [ReadMap.argument,words.identity]
  rwa [ReadMap.operation,a,b,Operation.mapOperands_identity] at found

end Vive.Core.SSA
