-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Propagation
import Vive.Core.Typing.Monotone

namespace Vive.Core.Typing.Flow
open Analysis
open Propagation (at_index includes_weaken within)

abbrev AtPC := Nat → Option Point

def lookup (table : Table) (pc : Nat) := (table[pc]?).join

def Accepts (g : Env) (atPC : AtPC) (pc : Nat) (s : Point) :=
  Found (atPC pc) (Weaker g s)

def Scoped (g : Env) (p : Point) :=
  p.frame.size = g.slots.size ∧ ∀ x ∈ p.frame.toList, States.Bounded g.slots.size x

def Bounded (g : Env) (code : Array Instr) (atPC : AtPC) :=
  ∀ pc ∈ List.range code.size, ∀ s ∈ (atPC pc).toList, Scoped g s

instance : Decidable (Bounded g code atPC) := by unfold Bounded Scoped States.Bounded; infer_instance

/-- Assignments need only satisfy the entry and edge constraints.
    Parent lists may have any order. Dead sites need no annotation. -/
structure Solution (g : Env) (code : Array Instr) (atPC : AtPC) : Prop where
  scope : Bounded g code atPC
  entry : 0 < code.size → Accepts g atPC 0 ⟨Typing.entry g,none⟩
  next : ∀ pc s ins, atPC pc = some s → code[pc]? = some ins →
    ∀ k out, Next g pc s ins k out → k < code.size ∧ Accepts g atPC k out

def Finer (g : Env) (code : Array Instr) (a b : AtPC) :=
  ∀ pc < code.size, ∀ s, a pc = some s → Accepts g b pc s

def Principal (g : Env) (code : Array Instr) (t : Table) : Prop :=
  Solution g code (lookup t) ∧ ∀ u, Solution g code u → Finer g code (lookup t) u

private theorem indexed {i : Nat} : lookup t i = some s ↔ t[i]? = some (some s) := by
  unfold lookup
  cases t[i]? <;> simp

theorem scoped_of_weaker (w : Weaker g a b) (scope : Scoped g b) : Scoped g a := by
  refine ⟨w.1.1,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
  rw [Array.getElem?_toList] at hi
  have bound : i < b.frame.size := by rw [w.1.2.1,← w.1.1]; exact (Array.getElem?_eq_some_iff.mp hi).1
  have cell := w.1.get i
  simp only [hi,getElem?_pos b.frame i bound,Option.getD_some] at cell
  exact fun k hk => scope.2 b.frame[i] (by simp) k (States.parents cell hk)

private def canonical (g : Env) (s : Point) :=
  {s with frame := s.frame.mapIdx fun i x => States.normalize (g.slot i) g.slots.size x}

private theorem to_order (h : Weaker g a b) (scope : Scoped g b) : Context.Below g a (canonical g b) := by
  refine ⟨(Domain.arrays_iff _).mpr ⟨by simp [canonical,h.1.1,h.1.2.1],?_⟩,h.2.imp_right Eq.symm⟩
  intro i x y hx hy
  simp only [canonical,Array.getElem?_mapIdx,Option.map_eq_some'] at hy
  obtain ⟨u,hu,rfl⟩ := hy
  have cell := h.1.get i
  simp only [hx,hu,Option.getD_some] at cell
  exact States.to_normal cell (scope.2 _ (by simpa using Array.mem_of_getElem? hu))

private theorem from_order (h : Context.Below g a (canonical g b)) (scope : Scoped g b) : Weaker g a b := by
  have size : (canonical g b).frame.size = g.slots.size := by simp [canonical,scope.1]
  apply Weaker.trans (Context.fits h size)
  refine ⟨⟨size,scope.1,?_⟩,.inr rfl⟩
  intro i mem
  have bound : i < b.frame.size := by simpa [scope.1] using mem
  simp only [canonical,Array.getElem?_mapIdx,getElem?_pos b.frame i bound,Option.map_some,Option.getD_some]
  exact States.from_normal (scope.2 _ (by simp))

private def normalized (g : Env) (code : Array Instr) (atPC : AtPC) : Table :=
  Array.ofFn fun i : Fin code.size => (atPC i).map (canonical g)

private theorem target (hi : k < code.size) :
    (normalized g code atPC)[k]? = some ((atPC k).map (canonical g)) := by
  simp [normalized,hi]

private theorem normalized_iff (scope : Bounded g code atPC) (hi : k < code.size) :
    Includes g (normalized g code atPC) (k,t) ↔ Accepts g atPC k t := by
  simp only [Includes,Propagation.Includes,rules,target hi,Option.some.injEq,exists_eq_left']
  cases hit : atPC k with
  | none => simp [Accepts,Found,hit,Context.optional]; intro h; contradiction
  | some s =>
    have bound := scope k (List.mem_range.mpr hi) s (by simp [hit])
    simp only [Accepts,Found,hit,Option.some.injEq,exists_eq_left',Option.map_some]
    exact ⟨fun h => from_order h bound,fun h => to_order h bound⟩

private theorem start_below (s : Solution g code atPC) :
    (tables g).le (start g code) (normalized g code atPC) := by
  refine (Domain.arrays_iff _).mpr ⟨by simp [start,Propagation.start,rules,normalized],?_⟩
  intro pc x y hx hy
  have bound : pc < code.size := by simpa [start,Propagation.start] using (Array.getElem?_eq_some_iff.mp hx).1
  by_cases entryPC : pc = 0
  · subst pc
    obtain ⟨v,hv,fit⟩ := (normalized_iff s.scope bound).mpr (s.entry bound)
    cases Option.some.inj (hv.symm.trans hy)
    simp [start,Propagation.start,rules,bound] at hx
    rw [← hx]; exact fit
  have nil : (start g code)[pc]? = some none := by
    simp [start,Propagation.start,rules,Array.getElem?_setIfInBounds,Ne.symm entryPC,bound]
  cases Option.some.inj (nil.symm.trans hx)
  rw [target bound] at hy
  cases h : atPC pc with
  | none => simp [h] at hy; cases hy; trivial
  | some v =>
    simp [h] at hy; cases hy
    change (canonical g v).frame.size = g.slots.size
    simp [canonical,(s.scope _ (List.mem_range.mpr bound) v (by simp [h])).1]

private theorem narrower (s : Solution g code atPC) (le : (tables g).le a (normalized g code atPC)) :
    Finer g code (lookup a) atPC := fun _ bound _ point =>
  (normalized_iff s.scope bound).mp (at_index le (indexed.mp point))

private theorem bounded_by (h : Finer g code a b) (ok : Bounded g code b) : Bounded g code a := by
  intro i hi x hx
  obtain ⟨y,hy,le⟩ := h i (List.mem_range.mp hi) x (by simpa using hx)
  exact scoped_of_weaker le (ok i hi y (by simp [hy]))

/-- A solution bounds every layer, including intermediate arrivals that
    carry additional projections, fewer loan parents or a vacancy fact. -/
private theorem solved (s : Solution g code atPC) :
    ∃ t, Inferred g code t ∧ Finer g code (lookup t) atPC := by
  obtain ⟨t,path,le⟩ := within (code := code) (start_below s) (by
    intro a le pc state ins hit fetched k out next
    have hi := (Array.getElem?_eq_some_iff.mp fetched).1
    obtain ⟨b,hb,weak⟩ := narrower s le pc hi state (indexed.mpr hit)
    obtain ⟨v,edge,w⟩ := next.weaker weak
    obtain ⟨bound,u,hu,final⟩ := s.next pc b ins hb fetched k v edge
    exact (normalized_iff s.scope bound).mpr ⟨u,hu,w.trans final⟩)
  exact ⟨t,path,narrower s le⟩

private theorem accept (path : Inferred g code t) (scope : Bounded g code (lookup t))
    (edge : Includes g t (k,out)) : k < code.size ∧ Accepts g (lookup t) k out := by
  obtain ⟨opt,hit,le⟩ := edge
  cases opt with
  | none => contradiction
  | some v =>
    have bound : k < code.size := by
      have len := ((Domain.arrays_iff _).mp path.closed.1).1
      simpa [← len,start,Propagation.start] using (Array.getElem?_eq_some_iff.mp hit).1
    have atK := indexed.mpr hit
    have valid := scope _ (List.mem_range.mpr bound) v (by simp [atK])
    exact ⟨bound,v,atK,Context.fits le valid.1⟩

/-- Among all assignments satisfying the independent entry, scope and
    successor constraints, inference computes the least. -/
theorem principal (path : Inferred g code t) (scope : Bounded g code (lookup t)) : Principal g code t := by
  refine ⟨⟨scope,?_,?_⟩,?_⟩
  · intro nonempty
    have first : Includes g (start g code) (0,⟨entry g,none⟩) :=
      ⟨_,by simp [start,Propagation.start,rules,nonempty],(Context.optional g).refl _⟩
    exact (accept path scope (includes_weaken path.closed.1 first)).2
  · exact fun pc s ins point hit k out edge =>
      accept path scope (path.closed.2 pc s ins (indexed.mp point) hit k out edge)
  · intro u ok
    obtain ⟨_,other,le⟩ := solved ok
    rwa [← path.unique other] at le

theorem solution_iff :
    (∃ t, Inferred g code t ∧ Bounded g code (lookup t)) ↔ ∃ u, Solution g code u := by
  constructor
  · rintro ⟨t,path,scope⟩; exact ⟨lookup t,(principal path scope).1⟩
  · rintro ⟨u,ok⟩
    obtain ⟨t,path,le⟩ := solved ok
    exact ⟨t,path,bounded_by le ok.scope⟩

/-- No table of guessed states or candidate solutions is needed. -/
instance : Decidable (∃ a, Solution g code a) :=
  match infer g code with
  | .failed _ no => isFalse fun has => let ⟨t,path,_⟩ := solution_iff.mpr has; no t path
  | .found t path =>
    if ok : Bounded g code (lookup t) then isTrue (solution_iff.mp ⟨t,path,ok⟩)
    else isFalse fun has => by
      obtain ⟨u,other,ok'⟩ := solution_iff.mpr has
      exact ok (other.unique path ▸ ok')

/-- Explicit annotations can include unreachable addresses and use
    different parent orderings. Their checked part is always a solution. -/
theorem explicit (ok : WellTyped p root n) (mem : q ∈ p.procs) (impl : body q) :
    Solution (env p q.decl n.plan) q.code (n.point q.decl.name) := by
  have h := (ok.atProc q mem).2
  rw [if_pos impl] at h
  refine ⟨?_,fun _ => h.2.1,?_⟩
  · intro pc bound s hs
    obtain ⟨_,width,_,_,marks⟩ := (h.2.2 pc (List.mem_range.mp bound) s (by simpa using hs)).1
    refine ⟨width,?_⟩
    intro x hx
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
    exact width ▸ (marks (x,i) (List.mem_zipIdx_iff_getElem?.mpr hi)).1
  intro pc s ins hs hit k out edge
  obtain ⟨_,actual,found,_,_,valid⟩ := h.2.2 pc (Array.getElem?_eq_some_iff.mp hit).1 s hs
  cases Option.some.inj (found.symm.trans hit)
  exact valid _ _ edge

end Vive.Core.Typing.Flow
