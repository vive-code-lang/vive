-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Lists
import ViveProofs.Packages.Propagation
import Vive.Compiler.Package.Dependencies
import ViveProofs.Packages.Enumeration

/-! Requirements descend from a declaration along any number of calls.
    The propagation code works backwards, including through cycles. -/
namespace ViveProofs.Packages.Dependencies
open Vive.Core
open Vive.Compiler.Package (Dependencies)
open Vive.Compiler.Package.Dependencies (Row Index)
open Vive.Compiler.Package.Propagation (Table)

variable {α β : Type} [BEq α] (d : Dependencies α)

def Depends (rows : List (Row α)) (caller callee : String) : Prop :=
  ∃ r ∈ rows, r.name = caller ∧ callee ∈ r.calls

/-- Initial value at a symbol, accounting for the last declaration in
    input order when names repeat. Sparse tables omit empty entries. -/
def seed (rows : List (Row α)) (n : String) :=
  rows.foldl (fun acc row =>
    if row.name == n && (row.value != d.empty || !d.sparse) then row.value else acc) d.empty

private def index (rows : List (Row α)) := rows.foldl d.add {}

private theorem emitted (rs : List String) (callers : Table (List String)) :
    a ∈ (rs.foldl (Dependencies.addCaller caller) callers).getD c [] ↔
      a ∈ callers.getD c [] ∨ a = caller ∧ c ∈ rs := by
  induction rs generalizing callers with
  | nil => simp
  | cons n rs ih =>
    rw [List.foldl_cons,ih]
    rw [Dependencies.addCaller,Std.HashMap.getD_alter]
    by_cases eq : n = c
    · subst n
      simp only [beq_self_eq_true,↓reduceIte,Option.getD_some,←Std.HashMap.getD_eq_getD_getElem?,List.mem_cons]
      by_cases eq : a = caller <;> simp [eq]
    · simp [eq,Ne.symm eq]

@[simp] private theorem index_append (rs : List (Row α)) (r : Row α) :
    index d (rs ++ [r]) = d.add (index d rs) r := by simp [index]

@[simp] private theorem seed_append (rs : List (Row α)) (r : Row α) (n) :
    seed d (rs ++ [r]) n =
      if r.name == n && (r.value != d.empty || !d.sparse) then r.value else seed d rs n := by
  simp [seed]

private theorem users (rs : List (Row α)) (n c) :
    n ∈ (index d rs).callers.getD c [] ↔ Depends rs n c := by
  induction rs using fromLast with
  | nil => simp [index,Depends]
  | append_singleton rs r ih =>
    rw [index_append]
    simp only [Dependencies.add]
    rw [emitted,ih]
    simp [Depends,or_and_right,exists_or,eq_comm]

private theorem initial (rs : List (Row α)) (n) :
    (index d rs).table.getD n d.empty = seed d rs n := by
  induction rs using fromLast with
  | nil => simp [index,seed]
  | append_singleton rs r ih =>
    rw [index_append,seed_append]
    simp only [Dependencies.add]
    cases r.value != d.empty || !d.sparse <;> simp [Std.HashMap.getD_insert,ih]

private theorem seed_mem (rs : List (Row α)) (n) :
    seed d rs n = d.empty ∨ ∃ r ∈ rs, r.name = n ∧ seed d rs n = r.value := by
  induction rs using fromLast with
  | nil => exact .inl rfl
  | append_singleton rs r ih =>
    rw [seed_append]
    split
    · rename_i yes
      exact .inr ⟨r,by simp,by simpa using (Bool.and_eq_true_iff.mp yes).1,rfl⟩
    · rcases ih with empty | ⟨a,m,name,val⟩
      · exact .inl empty
      · exact .inr ⟨a,List.mem_append_left _ m,name,val⟩

private theorem scheduled [LawfulBEq α] {rs : List (Row α)} (m : r ∈ rs) (nonempty : r.value ≠ d.empty) :
    r.name ∈ (index d rs).pending := by
  induction rs using fromLast with
  | nil => cases m
  | append_singleton rs row ih =>
    rw [index_append]
    simp only [Dependencies.add]
    rcases List.mem_append.mp m with in_ | hit
    · split <;> simp [ih in_]
    · have := List.mem_singleton.mp hit
      subst row
      simp [nonempty]

/-- Local obligations inherited through zero or more call sites. -/
inductive Inherits (calls : String → String → Prop) (origin : String → Prop) : String → Prop where
  | own (mem : origin n) : Inherits calls origin n
  | call (via : calls n c) (req : Inherits calls origin c) : Inherits calls origin n

theorem Inherits.congr (edges : ∀ n c, calls n c ↔ calls' n c)
    (local_ : ∀ n, origin n ↔ origin' n) : Inherits calls origin n ↔ Inherits calls' origin' n := by
  have e : calls = calls' := funext fun n => funext fun c => propext (edges n c)
  have v : origin = origin' := funext fun n => propext (local_ n)
  rw [e,v]

/-- Last stored row for the given name. -/
def stored (rs : List (Row α)) (n : String) :=
  rs.reverse.find? fun r => r.name == n && (r.value != d.empty || !d.sparse)

theorem seeded (rs : List (Row α)) (n : String) :
    seed d rs n = ((stored d rs n).map (·.value)).getD d.empty := by
  induction rs using fromLast with
  | nil => rfl
  | append_singleton rs r ih =>
    rw [seed_append,ih]
    unfold stored
    rw [List.reverse_append]
    cases flag : r.name == n && (r.value != d.empty || !d.sparse) <;> simp [flag]

theorem analyzeM_ok {ws : List σ} {describe : σ → Result (Row α)} :
    (∃ table, d.analyzeM ws describe = .ok table) ↔ ∀ w ∈ ws, ∃ r, describe w = .ok r := by
  unfold Dependencies.analyzeM
  rw [Lists.foldlM_mapM,←mapM_exists]
  cases ws.mapM describe <;> simp [bind,Except.bind,pure,Except.pure]

/-- An interpretation by finite sets of labels. An update contributes
    exactly the offered labels and reports a change only on strict growth. -/
structure Labels (β : Type) where
  view : α → List β
  value : List β → α
  empty : view d.empty = []
  encode : ∀ xs b, b ∈ view (value xs) ↔ b ∈ xs
  same : d.extend x y = none → view y ⊆ view x
  union : d.extend x y = some z → ∀ b, b ∈ view z ↔ b ∈ view x ∨ b ∈ view y
  novel : d.extend x y = some z → ∃ b ∈ view z, b ∉ view x

namespace Labels
variable {d} (l : Labels d β) (rs : List (Row α))

def Needs (b : β) := Inherits (Depends rs) (fun n => b ∈ l.view (seed d rs n))

private def available := rs.flatMap fun r => l.view r.value

private def domain : Propagation.Domain (d.flow (index d rs).callers) where
  le x y := l.view x ⊆ l.view y
  refl _ := fun {_} m => m
  trans h k := fun {_} m => k (h m)
  accept _ := id
  mono _ _ _ h := h
  unchanged h := l.same h
  grows h := fun {_} m => (l.union h _).mpr (.inl m)
  receives h := fun {_} m => (l.union h _).mpr (.inr m)
  least h k g := fun {_} m => ((l.union h _).mp m).elim (fun e => k e) (fun e => g e)

private theorem seed_in (m : b ∈ l.view (seed d rs n)) : b ∈ l.available rs := by
  rcases seed_mem d rs n with empty | ⟨r,hit,_,eq⟩
  · simp [empty,l.empty] at m
  · exact List.mem_flatMap.mpr ⟨r,hit,eq ▸ m⟩

private noncomputable def bound : (l.domain rs).Bound := by
  classical
  let all := l.available rs
  exact {
    limit := fun _ => l.value all
    closed := fun _ _ _ => (l.domain rs).refl _
    names := rs.map (·.name)
    targets := by
      intro n t mem
      obtain ⟨r,hr,eq,_⟩ := (users d rs t n).mp mem
      exact List.mem_map.mpr ⟨r,hr,eq⟩
    rank := fun _ v => (all.map fun b => if b ∈ l.view v then 0 else 1).sum
    decrease := by
      intro n x y z change valid
      obtain ⟨b,got,lack⟩ := l.novel change
      apply Propagation.Domain.sum_lower ((l.encode _ _).mp (valid got))
      · simp [got,lack]
      · intro i
        by_cases h : i ∈ l.view x
        · simp [h,(l.union change _).mpr (.inl h)]
        · simp only [h,↓reduceIte]; split <;> decide }

private theorem solution [LawfulBEq α] :
    (l.domain rs).Solution (seed d rs) (fun n => (d.solve (index d rs)).getD n d.empty) := by
  have same : seed d rs = (d.flow (index d rs).callers).read (index d rs).table :=
    funext fun n => (initial d rs n).symm
  rw [same]
  apply Propagation.Domain.solve (l.bound rs)
  · intro n b mem
    change b ∈ l.view (l.value (l.available rs))
    rw [←same] at mem
    exact (l.encode _ _).mpr (l.seed_in rs mem)
  · intro n off c _ b mem
    change b ∈ l.view ((index d rs).table.getD n d.empty) at mem
    rw [initial] at mem
    rcases seed_mem d rs n with empty | ⟨r,hit,name,eq⟩
    · simp [empty,l.empty] at mem
    · have neq : r.value ≠ d.empty := by intro z; simp [eq,z,l.empty] at mem
      exact False.elim (off (name ▸ scheduled d hit neq))

private theorem solved [LawfulBEq α] (b : β) (n : String) :
    b ∈ l.view ((d.solve (index d rs)).getD n d.empty) ↔ l.Needs rs b n := by
  classical
  have answer := l.solution rs
  constructor
  · intro m
    let ideal := fun n => l.value ((l.available rs).filter fun b => l.Needs rs b n)
    have exact_ (c : String) (i : β) : i ∈ l.view (ideal c) ↔ i ∈ l.available rs ∧ l.Needs rs i c := by
      simp [ideal,l.encode]
    have init : (l.domain rs).Below (seed d rs) ideal := fun c {_} own =>
      (exact_ _ _).mpr ⟨l.seed_in rs own,.own own⟩
    have closed : (l.domain rs).Closed ideal := by
      intro src dst edge i got
      obtain ⟨m,h⟩ := (exact_ src i).mp got
      exact (exact_ dst i).mpr ⟨m,.call ((users d rs dst src).mp edge) h⟩
    exact ((exact_ n b).mp (answer.least ideal init closed n m)).2
  · intro path
    unfold Needs at path
    induction path with
    | own mem => exact answer.grows _ mem
    | call via _ ih => exact answer.closed _ _ ((users d rs _ _).mpr via) ih

theorem analyze [LawfulBEq α] (ws : List σ) (describe : σ → Row α) (b : β) (n : String) :
    b ∈ l.view ((d.analyze ws describe).getD n d.empty) ↔ l.Needs (ws.map describe) b n := by
  simpa [Dependencies.analyze,index,List.foldl_map] using l.solved (ws.map describe) b n

theorem analyzeM [LawfulBEq α] {ws : List σ} {describe : σ → Result (Row α)}
    (ran : d.analyzeM ws describe = .ok table) :
    ∃ rs, ws.mapM describe = .ok rs ∧ ∀ b n, b ∈ l.view (table.getD n d.empty) ↔ l.Needs rs b n := by
  unfold Dependencies.analyzeM at ran
  rw [Lists.foldlM_mapM] at ran
  obtain ⟨_,found,done⟩ := Result.bind_ok ran
  obtain ⟨rows,ok,built⟩ := Result.bind_ok found
  cases built
  cases done
  exact ⟨rows,ok,l.solved rows⟩

theorem owns (b : β) : b ∈ l.view (seed d rs n) ↔
    ∃ r, stored d rs n = some r ∧ b ∈ l.view r.value := by
  rw [seeded]
  cases stored d rs n <;> simp [l.empty]

end Labels

/-- Exact propagation of distinct provider or host grant names. -/
def strings : Labels Dependencies.names String where
  view := id
  value := id
  empty := rfl
  encode _ _ := Iff.rfl
  same := by
    intro x y h b m
    simp only [Dependencies.names_extend] at h
    split at h
    · rename_i empty
      apply Classical.byContradiction; intro absent
      have mem : b ∈ y.filter (!x.contains ·) := by simp [show b ∈ y from m,show b ∉ x from absent]
      rw [List.isEmpty_iff.mp empty] at mem
      cases mem
    · cases h
  union := by
    intro x y z h b
    simp only [Dependencies.names_extend] at h
    split at h
    · cases h
    · cases h
      by_cases present : b ∈ x <;> simp [present]
  novel := by
    intro x y z h
    simp only [Dependencies.names_extend] at h
    split at h
    · cases h
    · rename_i added
      cases h
      have nonempty : y.filter (!x.contains ·) ≠ [] := by simpa using added
      obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact ⟨b,List.mem_append_left _ hb,by simpa using (List.mem_filter.mp hb).2⟩

private def bitList (v : Nat) := (List.range v).filter (v.testBit ·)

@[simp] private theorem bitList_mem (v : Nat) (i : Nat) : i ∈ bitList v ↔ v.testBit i := by
  simp only [bitList,List.mem_filter,List.mem_range,and_iff_right_iff_imp]
  intro h
  apply Classical.byContradiction; intro high
  have le : v ≤ i := Nat.le_of_not_gt high
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt le Nat.lt_two_pow_self)] at h
  cases h

/-- Each set bit is one label. The interpretation works for arbitrary
    masks, independent of the number of ABI requirements. -/
def bits : Labels Dependencies.flags Nat where
  view := bitList
  value := fun xs => xs.foldr (fun i m => 2 ^ i ||| m) 0
  empty := rfl
  encode xs b := by
    induction xs with
    | nil => simp
    | cons i xs ih => simp only [bitList_mem] at ih; simp only [List.foldr_cons,bitList_mem,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,List.mem_cons,ih]; rw [eq_comm (a := i)]
  same := by
    intro x y h b m
    simp only [Dependencies.flags] at h
    split at h
    · rename_i eq
      rw [←eq_of_beq eq]
      simp [bitList_mem] at m ⊢
      exact .inr m
    · cases h
  union := by
    intro x y z h b
    simp only [Dependencies.flags] at h
    split at h
    · cases h
    · cases h; simp
  novel := by
    intro x y z h
    simp only [Dependencies.flags] at h
    split at h
    · cases h
    · rename_i ne
      cases h
      apply Classical.byContradiction; intro never
      have eq : x ||| y = x := Nat.eq_of_testBit_eq fun i => by
        cases a : x.testBit i <;> cases b : y.testBit i <;> simp [a,b]
        exact never ⟨i,by simp [b],by simp [a]⟩
      exact ne (by simp [eq])

@[simp] theorem bits_mem : b ∈ bits.view v ↔ v.testBit b := bitList_mem v b

/-- Some analyses seed a worker with its own key. Repeated rows can
    add edges but cannot erase that seed. -/
theorem keyedIndex (rs : List (Row (List String)))
    (keyed : ∀ r ∈ rs, r.value = [] ∨ r.value = [r.name]) :
    let i := rs.foldl Dependencies.names.add {}
    (∀ n c, n ∈ i.callers.getD c [] ↔ Depends rs n c) ∧
    (∀ n, (n ∈ i.pending ↔ ∃ r ∈ rs, r.name = n ∧ r.value = [n]) ∧
      i.table.getD n [] = if n ∈ i.pending then [n] else []) := by
  refine ⟨users Dependencies.names rs,?_⟩
  change ∀ n, (n ∈ (index Dependencies.names rs).pending ↔ _) ∧
    (index Dependencies.names rs).table.getD n [] =
      if n ∈ (index Dependencies.names rs).pending then [n] else []
  induction rs using fromLast with
  | nil => simp [index]
  | append_singleton rs r ih =>
    intro n
    obtain ⟨scheduled,lookup⟩ := ih (fun x h => keyed x (List.mem_append_left _ h)) n
    rw [index_append]
    simp only [Dependencies.add,show Dependencies.names.empty = [] from rfl,
      show Dependencies.names.sparse = true from rfl]
    rcases keyed r (by simp) with emp | own
    · simp [emp,lookup,scheduled,or_and_right,exists_or]
    · by_cases eq : r.name = n
      · subst n
        simp [own,or_and_right,exists_or]
      · simp [own,eq,Ne.symm eq,Std.HashMap.getD_insert,lookup,scheduled,or_and_right,exists_or]

end ViveProofs.Packages.Dependencies
