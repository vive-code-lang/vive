-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Meaning

/-! Symbolic SSA bindings on a graph, including equal columns and transitive parameter aliases. -/
namespace ViveProofs.Optimization.Naming.Dynamic
open Vive.Core SSA SSA.Builder
inductive Point where
  | site (pc : Nat)
  | exit (edge : Edge)

/-- Either the exit lookup selected the record or a straight-line
    search found it in the instruction's indexed column. -/
def Selected (cfg : CFG) (pc : Nat) (side : Exit) (i : Nat) (v : Value) :=
  (i,Definition.value v) ∈ changes cfg.effects[pc]! side ∧
    (cfg.effects[pc]!.definition side i = some (.value v) ∨
      ∃ k < cfg.heads.size, cfg.previous k i = some (pc,.value v))

inductive Symbol {cfg : CFG} (path : Routes cfg) : Point → Nat → Value → Prop where
  | fixed (has : cfg.fixedInputs[i]! = true) : Symbol path (.site pc) i (.input i)
  | current : Symbol path (.site pc) i (.param pc i)
  | common (pick : Edge → Value) (read : ∀ e, path.enters pc e → Symbol path (.exit e) i (pick e))
      (all : ∀ e, path.enters pc e → pick e = .param pc i ∨ pick e = key) : Symbol path (.site pc) i key
  | column (pick : Edge → Value) (left : ∀ e, path.enters pc e → Symbol path (.exit e) i (pick e))
      (right : ∀ e, path.enters pc e → Symbol path (.exit e) j (pick e)) : Symbol path (.site pc) i (.param pc j)
  | entry : Symbol path (.exit .entry) i (if cfg.entry[i]! then .input i else .vacant)
  | store (hit : Selected cfg k side i v) : Symbol path (.exit (.from k side)) i v
  | copy (hit : (i,.copy j) ∈ changes cfg.effects[k]! side) (src : Symbol path (.site k) j key) :
      Symbol path (.exit (.from k side)) i key
  | keep (none_ : i < cfg.entry.size → Keeps i (changes cfg.effects[k]! side)) (src : Symbol path (.site k) i key) :
      Symbol path (.exit (.from k side)) i key
  | redirect (first : Symbol path pos i (.param p j)) (final : Symbol path (.site p) j key) : Symbol path pos i key

abbrev Names {cfg : CFG} (path : Routes cfg) (pc i : Nat) := Symbol path (.site pc) i

abbrev Sends {cfg : CFG} (path : Routes cfg) (e : Edge) (i : Nat) := Symbol path (.exit e) i

def source (alive : Nat → Prop) : Point → Prop
  | .site pc | .exit (.from pc _) => alive pc
  | .exit .entry => True

def level (rank : Nat → Nat) : Point → Nat
  | .site pc | .exit (.from pc _) => rank pc
  | .exit .entry => 0

structure Ranked {cfg : CFG} (path : Routes cfg) where
  alive : Nat → Prop
  rank : Nat → Nat
  earlier : ∀ pc, alive pc → ∃ e, path.enters pc e ∧ source alive (.exit e) ∧ level rank (.exit e) < rank pc
  ordinary : ∀ {k : Nat} {side i v}, (i,.value v) ∈ changes cfg.effects[k]! side → Ground v

def Lower {path : Routes cfg} (r : Ranked path) (n : Nat) : Value → Prop
  | .param pc _ => r.alive pc ∧ r.rank pc ≤ n
  | _ => True

theorem Lower.of_ground (h : Ground v) : Lower r n v := by cases v <;> first | trivial | contradiction

theorem Lower.weaken (h : Lower r n v) (le : n ≤ k) : Lower r k v := by
  cases v <;> try trivial
  exact ⟨h.1,Nat.le_trans h.2 le⟩

private theorem early {path : Routes cfg} (r : Ranked path) (live : r.alive pc) (pick : Edge → Value)
    (all : ∀ e, path.enters pc e → pick e = .param pc i ∨ pick e = key)
    (at_ : ∀ e, path.enters pc e → source r.alive (.exit e) → Lower r (level r.rank (.exit e)) (pick e)) :
    ∃ n < r.rank pc, Lower r n key := by
  obtain ⟨e,hit,alive,lt⟩ := r.earlier pc live
  have known := at_ e hit alive
  rcases all e hit with self | val
  · rw [self] at known
    have := known.2
    omega
  exact ⟨_,lt,val ▸ known⟩

theorem Symbol.rank {path : Routes cfg} (r : Ranked path) (src : Symbol path pos i key) (alive : source r.alive pos) :
    Lower r (level r.rank pos) key := by
  induction src with
  | fixed | entry => repeat' first | trivial | split
  | store h => exact Lower.of_ground (r.ordinary h.1)
  | current | column => exact ⟨alive,Nat.le_refl _⟩
  | common pick _ all ih =>
    obtain ⟨_,le,low⟩ := early r alive pick all ih
    exact low.weaken (Nat.le_of_lt le)
  | copy _ _ ih | keep _ _ ih => exact ih alive
  | redirect _ _ one two =>
    obtain ⟨prev,lt⟩ := one alive
    exact (two prev).weaken lt

theorem common_rank {path : Routes cfg} (r : Ranked path) (live : r.alive pc) (pick : Edge → Value)
    (read : ∀ e, path.enters pc e → Sends path e i (pick e))
    (all : ∀ e, path.enters pc e → pick e = .param pc i ∨ pick e = key) :
    ∃ n < r.rank pc, Lower r n key :=
  early r live pick all (fun e hit h => (read e hit).rank r h)

end ViveProofs.Optimization.Naming.Dynamic
