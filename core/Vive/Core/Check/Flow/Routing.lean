-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Reach
import Vive.Core.Check.Flow.Predecessors

/-! The compiler memoizes every potentially ambiguous destination.
    An input at a transient PC has only one possible issuer. When
    queued behind a refusal it immediately follows a terminal site. -/

namespace Vive.Core.Check.Flow

theorem unretained (known : c.predecessors = predecessors c.code) (bound : dst < c.code.size)
    (forget : retains c dst = false) : Single c.code dst := by
  simpa [retains,known,predecessor_count _ _ bound,Single] using (Bool.or_eq_false_iff.mp forget).2

def InRange (c : Config) : Prop := ∀ {pc}, Reaches c pc → pc < c.code.size

structure Routes (c : Config) : Prop where
  valid : InRange c
  counts : c.predecessors = predecessors c.code
  feasible : ∀ pc op, c.possible pc op → op.canTakeFailure

theorem setup_routes (ok : InRange (setup p d code slots quiet plan detail)) :
    Routes (setup p d code slots quiet plan detail) :=
  ⟨ok,rfl,fun _ _ => setup_possible⟩

theorem Routes.single (route : Routes c) (used : Reaches c dst) (h : ¬retains c dst) :
    Single c.code dst := unretained route.counts (route.valid used) (Bool.eq_false_iff.mpr h)

theorem Routes.edge (route : Routes c) (h : k ∈ targets c pc) : k ∈ c.code[pc]!.successors :=
  List.mem_reverse.mp ((enabled_targets c pc _ (route.feasible pc)).subset h)

private theorem fetch (code : Array Instr) (h : pc < code.size) : code[pc]? = some code[pc]! := by
  rw [getElem?_pos code pc h,getElem!_pos code pc h]

theorem Routes.delayed (route : Routes c) (used : Reaches c pc) (send : targets c pc = [first,second])
    (transient : ¬retains c second) : targets c first = [] := by
  have la : Reaches c first := .step used (by simp [send])
  have lb : Reaches c second := .step used (by simp [send])
  have one := route.single lb transient
  have src := fetch _ (route.valid used)
  have dst := fetch _ (route.valid la)
  unfold targets at send
  generalize c.code[pc]! = ins at send src
  cases ins <;> try {solve | simp [enabled] at send}
  rename_i op yes no
  simp only [enabled] at send
  split at send <;> try {solve | simp at send}
  rename_i possible
  have ⟨e,f⟩ : no = first ∧ yes = second := by simpa using send
  subst no; subst yes
  have stop := one.refusal pc src (route.feasible _ _ possible) dst
  have sub := enabled_targets c first c.code[first]! (route.feasible first)
  rw [stop,List.reverse_nil] at sub
  exact List.eq_nil_of_sublist_nil sub

theorem targets_length (c : Config) (pc : Nat) : (targets c pc).length ≤ 2 := by
  unfold targets enabled
  repeat' split <;> try simp

theorem Sent.unique (a : Sent c pc input ins xs) (b : Sent c pc input ins ys) : xs = ys := by
  cases a <;> cases b <;> try rfl
  rename_i op a b y n h b' a' h'
  have equal := Except.ok.inj (h.symm.trans h')
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
  rfl

theorem Sent.target (send : Sent c pc input c.code[pc]! xs) (e : Edge) (mem : e ∈ xs) : e.1 ∈ Flow.targets c pc := by
  unfold Flow.targets
  rw [← send.enabled]
  exact List.mem_map.mpr ⟨e,mem,rfl⟩

private theorem single_edge {xs : List Edge} {a b : Edge} (count : (xs.map Prod.fst).count dst ≤ 1)
    (left : a ∈ xs) (right : b ∈ xs) (same : a.1 = dst) (also : b.1 = dst) : a = b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    have no (at_ : x.1 = dst) (e : Edge) (member : e ∈ xs) (here : e.1 = dst) : False := by
      have lt : 0 < (xs.map Prod.fst).count dst := List.count_pos_iff.mpr (List.mem_map.mpr ⟨e,member,here⟩)
      rw [List.map_cons,at_,List.count_cons_self] at count
      omega
    rcases List.mem_cons.mp left with rfl | l <;> rcases List.mem_cons.mp right with rfl | r
    · rfl
    · exact (no same _ r also).elim
    · exact (no also _ l same).elim
    · apply ih _ l r
      rw [List.map_cons,List.count_cons] at count
      omega

theorem Routes.unique_edge (route : Routes c) (one : Single c.code dst) (used : Reaches c pc)
    (sent : Sent c pc p c.code[pc]! xs) (l : a ∈ xs) (r : b ∈ xs) (h : a.1 = dst) (k : b.1 = dst) : a = b := by
  have le := (sent.targets (route.feasible pc)).count_le dst
  rw [List.count_reverse] at le
  have count := one.portion (route.valid used)
  have keep := (registered_contains c.code c.code[pc]!).count_le dst
  exact single_edge (Nat.le_trans le (Nat.le_trans keep count)) l r h k

end Vive.Core.Check.Flow
