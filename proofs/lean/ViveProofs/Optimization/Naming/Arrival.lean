-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Inventory
import Vive.Core.SSA.Derivation

/-! Finite reaching definitions in the original per-slot data flow, before assigning SSA names. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
structure Routes (cfg : CFG) where
  enters : Nat → Edge → Prop
  listed : ∀ {pc e}, enters pc e → e ∈ cfg.predecessors[pc]!

def changes (e : SiteEffects) : Exit → List (Nat × Definition)
  | .success => e.success | .refusal => e.refusal | .preflight => []

theorem definition (e : SiteEffects) (side : Exit) (i : Nat) : e.definition side i = (changes e side).lookup i := by
  cases side <;> rfl

/-- Multiple occurrences of the same destination agree on its definition. -/
def Stores (i : Nat) (ws : List (Nat × Definition)) (d : Definition) :=
  (i,d) ∈ ws ∧ ∀ x, (i,x) ∈ ws → x = d

theorem Stores.lookup (s : Stores i ws d) : ws.lookup i = some d := by
  cases h : ws.lookup i
  · have no := List.lookup_eq_none_iff.mp h _ s.1
    simp at no
  rename_i found
  obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp h
  have mem : (i,found) ∈ ws := by rw [eq]; exact List.mem_append_right a List.mem_cons_self
  rw [s.2 found mem]

theorem Keeps.lookup (none_ : Keeps i ws) : ws.lookup i = none := by
  cases h : ws.lookup i
  · rfl
  obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp h
  rw [eq] at none_
  exact (none_ _ (List.mem_append_right a List.mem_cons_self)).elim

mutual
  /-- A finite path carrying an original input, literal, instruction result
      or vacancy into a slot. The index counts edges since its definition. -/
  inductive Arrived {cfg : CFG} (path : Routes cfg) (v : Value) : Nat → Nat → Nat → Prop where
    | via (bound : i < cfg.entry.size) (arc : path.enters pc e) (sent : Delivered path v n e i) : Arrived path v (n+1) pc i

  inductive Delivered {cfg : CFG} (path : Routes cfg) (v : Value) : Nat → Edge → Nat → Prop where
    | entry (eq : (if cfg.entry[i]! then Value.input i else .vacant) = v) : Delivered path v 0 .entry i
    | assign (written : Stores i (changes cfg.effects[k]! side) (.value v)) : Delivered path v 0 (.from k side) i
    | copy (written : Stores i (changes cfg.effects[k]! side) (.copy j)) (src : Arrived path v n k j) :
        Delivered path v n (.from k side) i
    | keep (hold : Keeps i (changes cfg.effects[k]! side)) (src : Arrived path v n k i) :
        Delivered path v n (.from k side) i
end

theorem Arrived.width {path : Routes cfg} (a : Arrived path v n pc i) : i < cfg.entry.size := by cases a; assumption

def At {cfg : CFG} (path : Routes cfg) (pc i : Nat) (v : Value) := ∃ n, Arrived path v n pc i

def On {cfg : CFG} (path : Routes cfg) (edge : Edge) (i : Nat) (v : Value) := ∃ n, Delivered path v n edge i

def Relay (from_ to_ : Value → Prop) := ∀ w, from_ w → to_ w

theorem Relay.refl : Relay p p := fun _ => id

theorem Relay.trans (h : Relay p q) (g : Relay q t) : Relay p t := fun w v => g w (h w v)

theorem Relay.via {path : Routes cfg} (inside : i < cfg.entry.size) (arc : path.enters pc e) :
    Relay (On path e i) (At path pc i) := fun _ ⟨_,sent⟩ => ⟨_,.via inside arc sent⟩

theorem Relay.keep {path : Routes cfg} (none_ : Keeps i (changes cfg.effects[pc]! side)) :
    Relay (At path pc i) (On path (.from pc side) i) := fun _ ⟨_,prev⟩ => ⟨_,.keep none_ prev⟩

theorem Arrived.before {path : Routes cfg} (a : Arrived path v n pc i) :
    ∃ e ∈ cfg.predecessors[pc]!, path.enters pc e ∧ ∃ m < n, Delivered path v m e i := by
  cases a with | via _ arc h => exact ⟨_,path.listed arc,arc,_,Nat.lt_succ_self _,h⟩

theorem Arrived.sole {path : Routes cfg} (a : Arrived path v n pc i) (one : cfg.predecessors[pc]! = [e]) :
    ∃ m < n, Delivered path v m e i ∧ Relay (On path e i) (At path pc i) := by
  obtain ⟨u,mem,arc,m,lt,got⟩ := a.before
  rw [one] at mem
  cases List.mem_singleton.mp mem
  exact ⟨m,lt,got,.via a.width arc⟩

theorem Delivered.inherit {path : Routes cfg} (a : Delivered path v n (.from k side) i) (no : Keeps i (changes cfg.effects[k]! side)) :
    Arrived path v n k i := by
  cases a with
  | keep _ h => exact h
  | assign w | copy w _ => exact (no _ w.1).elim

theorem Delivered.output {path : Routes cfg} (a : Delivered path v n (.from k side) i) (write : (i,.value w) ∈ changes cfg.effects[k]! side) :
    w = v := by
  cases a with
  | keep no _ => exact (no _ write).elim
  | assign all | copy all _ => cases all.2 _ write <;> rfl

theorem Delivered.source {path : Routes cfg} (a : Delivered path v n (.from k side) i) (write : (i,.copy j) ∈ changes cfg.effects[k]! side) :
    Arrived path v n k j ∧ Relay (At path k j) (On path (.from k side) i) := by
  cases a with
  | keep no _ => exact (no _ write).elim
  | assign all => cases all.2 _ write
  | copy all src =>
    cases all.2 _ write
    exact ⟨src,fun _ ⟨_,other⟩ => ⟨_,.copy all other⟩⟩

def Witness {cfg : CFG} (path : Routes cfg) (v : Value) (n : Nat) (key : Value) :=
  key = v ∨ ∃ m ≤ n, ∃ pc i, key = .param pc i ∧ Arrived path v m pc i

theorem Witness.more (h : Witness path v n k) (le : n ≤ N) : Witness path v N k := by
  rcases h with eq | ⟨m,lt,rest⟩
  · exact .inl eq
  exact .inr ⟨m,by omega,rest⟩

def Ground : Value → Prop
  | .param .. => False
  | _ => True

theorem Witness.ground (h : Witness path v n k) (done : Ground k) : k = v := by
  rcases h with eq | ⟨_,_,_,_,rfl,_⟩
  · exact eq
  contradiction

theorem Witness.parameter (h : Witness path v n (.param pc i)) (base : Ground v) :
    ∃ m ≤ n, Arrived path v m pc i := by
  rcases h with eq | ⟨m,le,k,j,same,old⟩
  · cases eq; contradiction
  cases same
  exact ⟨m,le,old⟩

theorem unchanged {cfg : CFG} (mark : cfg.fixedInputs[i]! = true) :
    cfg.entry[i]! = true ∧ ∀ (pc : Nat) side, Keeps i (changes cfg.effects[pc]! side) := by
  have yes : cfg.fixedInputs[i]? = some true := by
    cases get : cfg.fixedInputs[i]? with
    | none => simp [getElem!_def,get] at mark
    | some b => simpa [getElem!_def,get] using mark
  rw [cfg.fixed_eq,fixed_iff] at yes
  refine ⟨by simp [getElem!_def,yes.1],?_⟩
  intro pc side
  have both : Unwritten i cfg.effects[pc]! := by
    by_cases bound : pc < cfg.effects.size
    · rw [getElem!_pos cfg.effects pc bound]
      exact yes.2 _ (Array.getElem_mem bound)
    rw [getElem!_neg cfg.effects pc bound]
    exact ⟨keeps_nil,keeps_nil⟩
  cases side <;> first | exact both.1 | exact both.2 | exact keeps_nil

theorem Arrived.fixed {path : Routes cfg} (a : Arrived path v n pc i) (mark : cfg.fixedInputs[i]! = true) :
    v = .input i := by
  obtain ⟨on,holds⟩ := unchanged mark
  induction n generalizing pc with
  | zero => cases a
  | succ n ih =>
    cases a with
    | via _ _ sent =>
      cases sent with
      | entry eq => simpa [on] using eq.symm
      | assign w | copy w _ => exact (holds _ _ _ w.1).elim
      | keep _ last_ => exact ih last_

end ViveProofs.Optimization.Naming
