-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Request

/-! A specialization is allocated once under its declaration and
    nominal argument. Its generated suffix gives the position of
    its row after the authored monomorphic rows. Its solver cells
    keep the exact types of the closed header. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

open Persistence (Across)

def template (ts : Table) (k : Key) := ts.get! k.1

theorem get_of_hit {m : Std.HashMap String α} [Inhabited α] {k : String} (h : m[k]? = some x) : m.get! k = x := by
  simp [Std.HashMap.get!_eq_getElem!, Std.HashMap.getElem!_eq_getD_default, Std.HashMap.getD_eq_getD_getElem?, h]

structure Stored (q : Problem) (ts : Table) (k : Key) (name : String) : Prop where
  found : ts[k.1]? = some (template ts k)
  numeric : (q.env.domain k.2).isSome = true
  cells : ∃ sig, q.signatures[name]? = some sig ∧ Contract q.store sig (template ts k) k.2

theorem Stored.grow (h : Stored q ts k n) (step : Across q z) (slot : z.signatures[n]? = q.signatures[n]?) :
    Stored z ts k n := by
  obtain ⟨t, num, sig, seen, types⟩ := h
  exact ⟨t, by rw [step.env]; exact num, sig, slot.trans seen, types.grow step.store⟩

def Materialized (env : TypeEnv) (ts : Table) (k : Key) (name : String) (row : Inferred) :=
  row.work.path = (template ts k).path ∧ Specialized env (template ts k) k.2 name row.work.decl

theorem Materialized.name {n : String} (h : Materialized env ts k n r) : r.work.decl.name.text = n := h.2.1.name

structure Registry (base : Nat) (ts : Table) (q : Problem) (ns : Names) (rows : Array Inferred) : Prop where
  numbered : Numbered ns
  count : rows.size = base + ns.size
  stored : ∀ (k : Key) n, ns[k]? = some n → Stored q ts k n
  position : ∀ (k : Key) n, ns[k]? = some n →
    ∃ row, rows[base + suffix n]? = some row ∧ Materialized q.env ts k n row

abbrev Registered (base : Nat) (ts : Table) (q : Problem) (s : Instances) := Registry base ts q s.names s.rows

theorem Registry.empty (rows : Array Inferred) (ts q) : Registry rows.size ts q {} rows :=
  ⟨.empty, by simp, by simp, by simp⟩

theorem Registry.advance (h : Registry base ts q ns rows) (step : Across q z)
    (same : ∀ (k : Key) n, ns[k]? = some n → z.signatures[n]? = q.signatures[n]?) :
    Registry base ts z ns rows :=
  ⟨h.numbered, h.count, fun k n hit => (h.stored k n hit).grow step (same k n hit), by rw [step.env]; exact h.position⟩

theorem Registry.insert {k : Key} (h : Registry base ts q ns rows) (miss : ns[k]? = none)
    (stored : Stored q ts k (generated k.1 ns.size)) (value : Materialized q.env ts k (generated k.1 ns.size) row) :
    Registry base ts q (ns.insert k (generated k.1 ns.size)) (rows.push row) := by
  have count := h.count
  refine ⟨h.numbered.insert miss, by simp [fresh_size miss, count, Nat.add_assoc], ?_, ?_⟩
  · intro j n hit
    simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at hit
    split at hit
    · subst j; cases hit; exact stored
    · exact h.stored j n hit
  intro j n hit
  simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at hit
  split at hit
  · subst j
    cases hit
    exact ⟨row, by simp [suffix_generated, ← count], value⟩
  · obtain ⟨x, read, fact⟩ := h.position _ _ hit
    have prec : base + suffix n < rows.size := (Array.getElem?_eq_some_iff.mp read).1
    exact ⟨x, by simpa [Array.getElem?_push, Nat.ne_of_lt prec] using read, fact⟩

theorem Registry.member (h : Registry base ts q ns rows) (pos : base ≤ i) (read : rows[i]? = some r) :
    ∃ (k : Key) (n : String), ns[k]? = some n ∧ base + suffix n = i ∧ Materialized q.env ts k n r := by
  have len := h.count
  have bound := (Array.getElem?_eq_some_iff.mp read).1
  obtain ⟨k, n, val, which⟩ := h.numbered.covers (i-base) (by omega)
  obtain ⟨row, at_, made⟩ := h.position _ _ val
  have eq : base + suffix n = i := by omega
  rw [eq] at at_
  cases Option.some.inj (at_.symm.trans read)
  exact ⟨k, n, val, eq, made⟩

private theorem Registry.extend {k : Key} (h : Registry base ts q ns rows) (step : Across q z)
    (sigs : z.signatures = q.signatures.insert (generated k.1 ns.size) sig) : Registry base ts z ns rows := by
  apply h.advance step
  intro j n val
  have ne : generated k.1 ns.size ≠ n := fun e => h.numbered.fresh k.1 j (e.symm ▸ val)
  simp [sigs, Std.HashMap.getElem?_insert, ne]

theorem Issued.registered (step : Issued ts r a start q after_ z) (arg : Argument q r a) (more : Across q z)
    (h : Registered base ts q start) : Registered base ts z after_ := by
  cases step with
  | reused _ sigs => exact h.advance more (by simp [sigs])
  | made missing t lookup row path name source sigs types =>
    rename_i sig
    let k := key r a
    have keep := h.extend (k := k) more sigs
    have selected : template ts k = t := get_of_hit lookup
    apply keep.insert missing
    · refine ⟨?_, by rw [more.env]; exact arg.1, sig, ?_, ?_⟩
      · rw [selected]; exact lookup
      · rw [sigs]
        exact Std.HashMap.getElem?_insert_self
      · rw [selected]
        exact types
    · unfold Materialized
      rw [more.env, selected]
      exact ⟨path, source⟩

end ViveProofs.Inference.Templates
