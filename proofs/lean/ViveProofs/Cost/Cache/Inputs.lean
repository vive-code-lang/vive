-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Cache.Edits
import ViveProofs.Cost.Cache.Claims

/-! What a typed admission key records about direct calls. The first
    occurrence stores the callable header and its refusal flag; later
    occurrences share that observation. The worker also records the
    preservation claims needed by its sparse-table analysis. -/
namespace ViveProofs.Cost.Cache

open Vive.Core Admission
open Diagnostics.Cache (key)

def entry (c : Bodies) (n : String) := (header c.callees[n]!,c.withoutErr.contains n)

private def includeCall (names : List String) (ins : Instr) :=
  match Reads.target ins with
  | some n => if n ∈ names then names else n :: names
  | none => names

private abbrev Acc := MProd (Std.HashSet String) (MProd (List (Proc × Bool)) (List Ty))

private def Collected (c : Bodies) (acc : Acc) (names : List String) :=
  (∀ n, acc.1.contains n ↔ n ∈ names) ∧ acc.2.1 = names.map (entry c)

private def indices (i n : Nat) : Std.Range := ⟨i,n,1,Nat.zero_lt_one⟩

private theorem next_index (lt : i < n) :
    Stream.next? (indices i n) = some (i,indices (i+1) n) := by
  simp [indices,Stream.next?,lt]

private theorem projectLoop {f : Instr → MProd Std.Range Acc → Id (ForInStep (MProd Std.Range Acc))}
    (step : ∀ ins i, i < n → ∀ acc names, Collected c acc names →
      ∃ next, f ins ⟨indices i n,acc⟩ = .yield ⟨indices (i+1) n,next⟩ ∧
        Collected c next (includeCall names ins))
    (args : List Instr) (acc : Acc) (inv : Collected c acc names) (enough : i + args.length = n) :
    (forIn args ⟨indices i n,acc⟩ f).run.2.2.1 = (args.foldl includeCall names).map (entry c) := by
  induction args generalizing i acc names with
  | nil => exact inv.2
  | cons ins rest ih =>
    simp only [List.length_cons] at enough
    obtain ⟨a,e,v⟩ := step ins i (by omega) acc names inv
    rw [List.forIn_cons,e,List.foldl_cons]
    exact ih a v (by omega)

theorem calls_listed (c : Bodies) (b : Body) :
    (key c b).calls = (b.code.toList.foldl includeCall []).map (entry c) := by
  simp [key,inputs,Id.run,-List.map_append,-Array.foldl_toList]
  rw [←Array.forIn_toList]
  apply projectLoop (c := c) (i := 0) (n := b.code.size) (args := b.code.toList)
    (acc := ⟨{},[],(b.decl.slots ++ b.scope.slots).map (·.ty)⟩)
    (names := []) (inv := by simp [Collected]) (enough := by simp)
  intro ins i lt acc names inv
  simp only [next_index lt]
  split
  · split
    · rename_i h
      exact ⟨_,rfl,by simpa [includeCall,Reads.target,Reads.name,(inv.1 _).mp h] using inv⟩
    · rename_i h
      have absent := mt (inv.1 _).mpr h
      refine ⟨_,rfl,?_⟩
      simp only [includeCall,Reads.target,Reads.name,if_neg absent,Collected,List.map_cons]
      refine ⟨?_, by rw [inv.2]; rfl⟩
      intro m
      simp only [Std.HashSet.contains_insert,inv.1,List.mem_cons,Bool.or_eq_true,beq_iff_eq]
      rw [eq_comm (a := m)]
  · have skip : includeCall names ins = names := by
      cases ins <;> try rfl
      case step op y n bad => cases op <;> first | rfl | exact False.elim (bad _ _ _ _ _ _ rfl)
    rw [skip]
    repeat' first | exact ⟨_,rfl,inv⟩ | split

def Aligned (c : Bodies) (code : Array Instr) :=
  ∀ ins ∈ code, ∀ n, Reads.target ins = some n → (c.callees[n]!).name = n

private theorem collected_names (items : List Instr) (xs : List String) :
    n ∈ items.foldl includeCall xs ↔ n ∈ xs ∨ ∃ ins ∈ items, Reads.target ins = some n := by
  induction items generalizing xs with
  | nil => simp
  | cons i rest ih =>
    rw [List.foldl_cons,ih]
    simp only [List.mem_cons,exists_eq_or_imp]
    cases h : Reads.target i with
    | none => simp [includeCall,h]
    | some m => by_cases eq : n = m <;> by_cases mem : m ∈ xs <;> simp [includeCall,h,eq,mem,eq_comm]

theorem origin_call (hit : x ∈ (key c b).calls) :
    ∃ ins ∈ b.code, ∃ name, Reads.target ins = some name ∧ x = entry c name := by
  rw [calls_listed] at hit
  obtain ⟨n,m,eq⟩ := List.mem_map.mp hit
  obtain ⟨ins,seen,req⟩ := ((collected_names _ _).mp m).resolve_left (by simp)
  exact ⟨ins,Array.mem_toList_iff.mp seen,n,req,eq.symm⟩

theorem visited_call (site : ins ∈ b.code) (hit : Reads.target ins = some n)
    (name : (entry c n).1.name = n) : ∃ x ∈ (key c b).calls, x.1.name = n := by
  rw [calls_listed]
  have seen := (collected_names _ []).mpr (.inr ⟨ins,Array.mem_toList_iff.mpr site,hit⟩)
  exact ⟨entry c n,List.mem_map_of_mem seen,name⟩

private theorem installed (h : Aligned c b.code) (mem : x ∈ (key c b).calls) : x = entry c x.1.name := by
  obtain ⟨i,here,n,req,rfl⟩ := origin_call mem
  have same : (entry c n).1.name = n := h i here n req
  rw [same]

theorem observed_calls (valid : Aligned c b.code) (site : ins ∈ b.code) (hit : Reads.target ins = some n) :
    entry c n ∈ (key c b).calls ∧ ∀ x ∈ (key c b).calls, x.1.name = n → x = entry c n := by
  obtain ⟨x,here,eq⟩ := visited_call site hit (valid _ site _ hit)
  have h := installed valid here
  rw [eq] at h
  exact ⟨h ▸ here,fun _ mem same => same ▸ installed valid mem⟩

/-- Recover a directly called signature and its ordinary exit policy
    from the stored key, including duplicate occurrences in the code. -/
theorem same_call (left : Aligned a x.code) (right : Aligned b y.code)
    (same : (key a x).calls = (key b y).calls)
    (mem : ins ∈ x.code) (hit : Reads.target ins = some n) : entry a n = entry b n := by
  have name : (entry a n).1.name = n := left _ mem _ hit
  have seen := (observed_calls left mem hit).1
  rw [same] at seen
  have src := installed right seen
  rw [name] at src
  exact src

/-- Every requested target occupies the same position in both keys,
    even if a lookup would yield a different or missing header. -/
theorem requested
    (code : x.code = y.code) (same : (key a x).calls = (key b y).calls)
    (mem : ins ∈ x.code) (hit : Reads.target ins = some n) : entry a n = entry b n := by
  rw [calls_listed,calls_listed,←code] at same
  have seen := (collected_names _ []).mpr (.inr ⟨ins,Array.mem_toList_iff.mpr mem,hit⟩)
  exact List.map_inj_left.mp same n seen

def Planned (b : Body) := b.needs = [] ∨ b.needs = CallFrame.demands b.code

theorem planned (callees flags b) : Planned (Body.elaborate callees flags b) := by
  unfold Planned Body.elaborate
  split <;> dsimp <;> split <;> simp

theorem earlier_planned (old : Earlier j n b) : Planned b := by
  obtain ⟨d,_,_,hit⟩ := old
  unfold Diagnostics.Cache.body at hit
  cases e : resolveBody _ _ _ _ <;> rw [e] at hit
  · contradiction
  · cases Except.ok.inj hit; exact planned _ _ _

theorem demand_eq (c : Bodies) (plan : Planned x) :
    (key c x).preserved = CallFrame.projected (c.plan x) (CallFrame.demands x.code) := by
  change CallFrame.projected _ x.needs = _
  rcases plan with empty | actual
  · have p : c.plan x = {} := by simp [Bodies.plan,empty]
    simp [p,empty,CallFrame.projected,Std.HashSet.contains_empty]
  · rw [actual]

theorem key_choices (left : Aligned a x.code) (right : Aligned b y.code) (old : Planned x) (new : Planned y)
    (same : (key a x).calls = (key b y).calls) (claims : (key a x).preserved = (key b y).preserved)
    (code : x.code = y.code) (input : x.input = y.input) :
    Policy.choices x.input x.code a.withoutErr (a.plan x) = Policy.choices y.input y.code b.withoutErr (b.plan y) := by
  rw [demand_eq _ old,demand_eq _ new,←code] at claims
  rw [←code,←input]
  apply Policy.choices_eq claims
  intro name ts args yes no mem
  exact congrArg Prod.snd (same_call left right same mem rfl)

end ViveProofs.Cost.Cache
