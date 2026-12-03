-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Cache.Policy

/-! Projection of call-preservation claims in a worker's admission key.
    A table fact in the principal assignment comes from a literal sparse
    constructor. Forwarding an initialized table demands the corresponding
    call operand, so a projected plan determines every observed transfer. -/
namespace ViveProofs.Cost.Cache.Policy

open Vive.Core VacantSuffix
open Vive.Analysis.Flat

def Seeded (code : Array Instr) (i : Nat) :=
  ∃ size yes no, .step (.sinit i (.lit size)) yes no ∈ code

private def track (slots : Std.HashSet Nat) : Instr → Std.HashSet Nat
  | .step (.sinit i (.lit _)) .. | .step (.compactKeep i _) .. => slots.insert i
  | _ => slots

private theorem tracked {lst : List Instr} {s : Std.HashSet Nat}
    (ok : i ∈ s ∨ .step (.sinit i (.lit n)) y z ∈ lst) : i ∈ lst.foldl track s := by
  induction lst generalizing s with
  | nil => simpa using ok
  | cons h hs ih =>
    rw [List.foldl_cons]
    apply ih
    rcases ok with seen | mem
    · left; unfold track; split <;> simp [seen]
    rcases List.mem_cons.mp mem with rfl | rest
    · exact .inl (by simp [track])
    · exact .inr rest

theorem demanded (seed : Seeded code i) (called : .step (.call name ts args windows) y z ∈ code)
    (actual : (i,j) ∈ args.zipIdx) : (name,j) ∈ CallFrame.demands code := by
  let slots := code.foldl track {}
  have has : i ∈ slots := by
    obtain ⟨n,k,v,mem⟩ := seed
    unfold slots
    rw [← Array.foldl_toList]
    exact tracked (.inr (Array.mem_toList_iff.mpr mem))
  have populated : slots.isEmpty = false := Std.HashSet.isEmpty_eq_false_iff_exists_mem.mpr ⟨i,has⟩
  change (name,j) ∈ if slots.isEmpty then [] else CallFrame.forwards code slots.contains
  rw [if_neg (by simp [populated])]
  apply List.mem_flatMap.mpr
  refine ⟨_,Array.mem_toList_iff.mpr called,?_⟩
  apply List.mem_filterMap.mpr
  exact ⟨(i,j),actual,by simp [show slots.contains i = true from has]⟩

theorem projected (need : (name,j) ∈ needs) :
    (name,j,ok) ∈ CallFrame.projected plan needs ↔ plan.contains (name,j,ok) := by
  constructor
  · intro h
    obtain ⟨⟨n,i⟩,_,m⟩ := List.mem_flatMap.mp h
    exact (List.mem_filter.mp m).2
  intro h
  apply List.mem_flatMap.mpr
  refine ⟨(name,j),need,?_⟩
  exact List.mem_filter.mpr ⟨by cases ok <;> simp,h⟩

def Projected (code : Array Instr) (x y : CallFrame.Plan) :=
  CallFrame.projected x (CallFrame.demands code) = CallFrame.projected y (CallFrame.demands code)

private theorem all_same {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  exact ⟨fun ok x m => (h x m) ▸ ok x m, fun ok x m => (h x m).symm ▸ ok x m⟩

theorem keeps (p : Projected code a b) (seed : Seeded code i) (mem : .step op y n ∈ code) :
    CallFrame.keeps a i ok op = CallFrame.keeps b i ok op := by
  cases op <;> try rfl
  case call name ts args windows =>
    apply all_same
    intro ⟨index,j⟩ occurrence
    by_cases eq : index = i
    · subst index
      have in_ := demanded seed mem occurrence
      have yes : a.contains (name,j,ok) = b.contains (name,j,ok) := by
        rw [Bool.eq_iff_iff,← projected in_,← projected in_,p]
      simp only [yes]
    · simp [bne_iff_ne.mpr eq]

def Good (code : Array Instr) (f : Option Fact) :=
  ∀ fact, f = some fact → Seeded code fact.table

private theorem good_none : Good code none := by intro _ h; contradiction

private theorem retained (h : Good code f) : Good code (retain f plan ok op) := by
  cases f with
  | none => exact good_none
  | some f =>
    simp only [retain,Option.filter]
    split
    · exact h
    · exact good_none

private theorem next_good (h : Good code f) (put : put? f op = some v) : Good code (some v) := by
  cases f with
  | none => contradiction
  | some f =>
    simp only [put?,bind,Option.bind] at put
    split at put <;> try contradiction
    split at put <;> try contradiction
    cases put
    intro _ same
    cases same
    exact h f rfl

private theorem effect_good (h : Good code f) (mem : .step op y n ∈ code) :
    Good code (effect f ok op plan).join := by
  unfold effect
  split
  · split
    · intro _ eq; cases eq; exact ⟨_,y,n,mem⟩
    · exact good_none
  · split
    · rename_i put
      split
      · exact next_good h put
      · exact good_none
    · exact retained h
  · exact retained h

private theorem edge_good (h : Good code f) (edge : (k,t) ∈ advance code plan pc f may) :
    Good code t := by
  unfold advance edges at edge
  split at edge <;> try contradiction
  rename_i ins fetch
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp fetch
  have mem : ins ∈ code := eq ▸ Array.getElem_mem bound
  cases ins with
  | ret | fault => contradiction
  | jump dst => cases Prod.mk.inj (List.mem_singleton.mp edge) |>.2; exact h
  | step op y n =>
    rcases List.mem_cons.mp edge with chosen | refusal
    · cases (Prod.mk.inj chosen).2
      exact effect_good h mem
    split at refusal <;> try contradiction
    obtain ⟨v,atV,eq⟩ := List.mem_map.mp refusal
    cases (Prod.mk.inj eq).2
    have yes := effect_good (ok := false) (plan := plan) h mem
    rw [Option.mem_def.mp (Option.mem_toList.mp atV)] at yes
    exact yes

theorem seeded (best : Principal (outcomes plan may) code a)
    (hi : i < code.size) (hit : a i = some f) : Good code f := by
  classical
  let keep := fun pc => (a pc).filter (fun x => decide (Good code x))
  have here {pc x} : keep pc = some x ↔ a pc = some x ∧ Good code x := by
    simp only [keep]
    cases a pc <;> simp [Option.filter]
    exact ⟨fun ⟨h,e⟩ => ⟨e,e ▸ h⟩,fun ⟨e,h⟩ => ⟨e.symm ▸ h,e⟩⟩
  have kept {pc x} (h : Accepts a pc x) (ok : Good code x) : Accepts keep pc x := by
    obtain ⟨u,hu,fit⟩ := h
    refine ⟨u,here.mpr ⟨hu,?_⟩,fit⟩
    rcases fit with rfl | rfl
    · exact good_none
    · exact ok
  have sol : Solution (outcomes plan may) code keep := by
    refine ⟨fun live => kept (best.1.entry live) good_none, ?_⟩
    intro pc x seen k t edge
    obtain ⟨old,ok⟩ := here.mp seen
    obtain ⟨bound,next⟩ := best.1.next _ _ old _ _ edge
    exact ⟨bound,kept next (edge_good ok edge)⟩
  obtain ⟨_,got,_⟩ := best.2 _ sol i hi f hit
  obtain ⟨eq,ok⟩ := here.mp got
  cases Option.some.inj (eq.symm.trans hit)
  exact ok

private theorem retain_eq (p : Projected code a b) (h : Good code f) (mem : .step op y n ∈ code) :
    retain f a ok op = retain f b ok op := by
  cases f with
  | none => rfl
  | some f => simp only [retain,Option.filter,keeps p (h f rfl) mem]

private theorem effect_eq (p : Projected code a b) (h : Good code f) (mem : .step op y n ∈ code) :
    effect f ok op a = effect f ok op b := by
  unfold effect
  split <;> simp only [retain_eq p h mem]

private theorem edges_eq {d : Proc} (claims : Projected code a b) (ok : Calls code old new) (h : Good code f) :
    advance code a pc f (d.mayRefuse old.contains) = advance code b pc f (d.mayRefuse new.contains) := by
  unfold advance edges
  split <;> try rfl
  rename_i ins fetch
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp fetch
  have mem : ins ∈ code := eq ▸ Array.getElem_mem bound
  have same := clear (pc := pc) d ok mem
  cases ins <;> try rfl
  case step op y n =>
    simp only [atSite] at same
    simp only [outcomes,same,effect_eq claims h mem]

theorem Calls.symm (calls : Calls code old new) : Calls code new old :=
  fun _ _ _ _ _ h => (calls _ _ _ _ _ h).symm

private theorem other {d : Proc} (claims : Projected code a b) (ok : Calls code old new)
    (run : VacantSuffix.solve code a (d.mayRefuse old.contains) = some table) :
    ∃ t, VacantSuffix.solve code b (d.mayRefuse new.contains) = some t ∧ Finer code.size (lookup t) (lookup table) := by
  have best := principal outcomes_monotone run
  obtain ⟨first,len,sol⟩ := solve_solution run
  apply solve_finer outcomes_monotone _ first
  refine ⟨sol.entry,?_⟩
  intro pc x hit k v edge
  have bound : pc < code.size := by
    by_cases lt : pc < code.size
    · exact lt
    · simp [edges,getElem?_neg code pc lt] at edge
  have changed := edges_eq (d := d) (pc := pc) claims ok (seeded best bound hit)
  unfold advance at changed
  rw [←changed] at edge
  exact sol.next _ _ hit _ _ edge

private theorem antisymm {a b : Table Fact} (x : a.size = n) (y : b.size = n)
    (ab : Finer n (lookup a) (lookup b)) (ba : Finer n (lookup b) (lookup a)) : a = b := by
  apply Array.ext (x.trans y.symm)
  intro i l r
  have lt : i < n := x ▸ l
  have same : lookup a i = lookup b i := by
    cases ha : lookup a i with
    | none =>
      cases hb : lookup b i with
      | none => rfl
      | some f => obtain ⟨_,e,_⟩ := ba _ lt _ hb; rw [ha] at e; contradiction
    | some f =>
      obtain ⟨g,hb,fit⟩ := ab _ lt _ ha
      obtain ⟨_,e,back⟩ := ba _ lt _ hb
      cases Option.some.inj (ha.symm.trans e)
      rw [hb]
      rcases fit with rfl | rfl <;> simp_all [Fits]
  simpa [lookup,l,r] using same

/-- Equality of the stored projections gives the same principal table,
    including failure on malformed successor graphs. -/
theorem solve_eq {d : Proc} (claims : Projected code a b) (ok : Calls code old new) :
    VacantSuffix.solve code a (d.mayRefuse old.contains) = VacantSuffix.solve code b (d.mayRefuse new.contains) := by
  cases r : VacantSuffix.solve code a (d.mayRefuse old.contains) with
  | none =>
    cases t : VacantSuffix.solve code b (d.mayRefuse new.contains) with
    | none => rfl
    | some table =>
      obtain ⟨_,done,_⟩ := other claims.symm ok.symm t
      rw [r] at done
      contradiction
  | some table =>
    obtain ⟨b',done,less⟩ := other claims ok r
    obtain ⟨_,again,back⟩ := other claims.symm ok.symm done
    cases Option.some.inj (r.symm.trans again)
    have eq := antisymm (solve_solution r).2.1 (solve_solution done).2.1 back less
    rw [done,eq]

private theorem expression (d : Proc) (code quiet plan pc op) :
    decision d code quiet plan pc op = (d.mayRefuse quiet.contains pc op &&
      !(code.any seeds && (VacantSuffix.solve code plan (d.mayRefuse quiet.contains)).any
        fun states => (put? states[pc]?.join.join op).isSome)) := by
  simp only [decision,possible,analyze]
  cases eq : code.any seeds <;> simp only [Bool.false_eq_true,↓reduceIte,Bool.false_and,Bool.true_and]
  · rfl
  · split <;> simp_all [Certificate.provesPut]

theorem choices_eq (claims : Projected code a b) (ok : Calls code old new) :
    choices d code old a = choices d code new b := by
  unfold choices
  apply Array.ext
  · simp
  intro i hi hi'
  have bound : i < code.size := by simpa using hi
  have same := clear (pc := i) d ok (Array.getElem_mem bound)
  rw [Array.getElem_mapIdx,Array.getElem_mapIdx]
  cases e : code[i] <;> try rfl
  case step op y n =>
    rw [e] at same
    unfold atSite at same
    simp only [atSite,expression,solve_eq claims ok,same]

end ViveProofs.Cost.Cache.Policy
