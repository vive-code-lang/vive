-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.TreeMap.Lemmas
import ViveProofs.Packages.Promises.Change
import ViveProofs.Packages.Loans.Arguments

/-! A contract publishes a set of serialized open obligations and a
    ceiling on effects after projecting private allocation sites. -/
namespace ViveProofs.Packages.Contracts
open Lean Vive.Core Vive.Compiler.Package

def Documents (xs : List Json) := ∀ x ∈ xs, Promises.item x = .document x.compress

private abbrev Index := Std.TreeMap String Json

def index (xs : List Json) : Index := Std.TreeMap.ofList (xs.map fun x => (x.compress,x))

def canonical (xs : List Json) := ((index xs).toList.map Prod.snd).toArray

theorem unique (xs : List Json) : Promises.unique xs = .arr (canonical xs) := by
  cases xs with
  | nil => rfl
  | cons x tail => cases tail <;> rfl

private theorem origins {t : Index} {xs : List (String × Json)} (read : (t.insertMany xs)[key]? = some v) :
    (key,v) ∈ xs ∨ t[key]? = some v := by
  induction xs generalizing t with
  | nil => right; simpa using read
  | cons entry xs ih =>
    obtain ⟨name,value⟩ := entry
    rw [Std.TreeMap.insertMany_cons] at read
    rcases ih read with m|hit
    · exact .inl (List.mem_cons_of_mem _ m)
    · rw [Std.TreeMap.getElem?_insert] at hit
      split at hit
      · rename_i same
        cases Std.LawfulEqCmp.eq_of_compare same
        cases Option.some.inj hit
        left; simp
      · right; exact hit

private theorem indexed (xs : List Json) (hit : (index xs)[k]? = some v) : v ∈ xs ∧ v.compress = k := by
  change (({} : Index).insertMany (xs.map fun x => (x.compress,x)))[k]? = some v at hit
  rcases origins hit with m|no
  · obtain ⟨item,mem,eq⟩ := List.mem_map.mp m
    obtain ⟨same,rfl⟩ := Prod.mk.inj eq
    exact ⟨mem,same⟩
  · simp at no

private theorem appears : j ∈ (canonical xs).toList ↔ ∃ key : String, (index xs)[key]? = some j := by
  simp [canonical,Std.TreeMap.mem_toList_iff_getElem?_eq_some]

private theorem inside (m : j ∈ (canonical xs).toList) : j ∈ xs :=
  let ⟨_,hit⟩ := appears.mp m
  (indexed xs hit).1

private theorem present (m : j ∈ xs) : ∃ k ∈ (canonical xs).toList, k.compress = j.compress := by
  have get : j.compress ∈ index xs := by simp [index,Std.TreeMap.mem_ofList]; exact ⟨j,m,rfl⟩
  have read : (index xs)[j.compress]? = some ((index xs)[j.compress]) := Std.TreeMap.getElem?_eq_some_getElem
  exact ⟨_,appears.mpr ⟨_,read⟩,(indexed xs read).2⟩

theorem items_exact (docs : Documents xs) : value ∈ items (canonical xs) ↔
    ∃ j ∈ xs, value = Promises.Item.document j.compress := by
  constructor
  · intro m
    obtain ⟨j,hit,rfl⟩ := List.mem_map.mp m
    exact ⟨j,inside hit,docs _ (inside hit)⟩
  · rintro ⟨j,m,rfl⟩
    obtain ⟨k,hit,same⟩ := present m
    exact List.mem_map.mpr ⟨k,hit,(docs _ (inside hit)).trans (congrArg Promises.Item.document same)⟩

def Within (xs ys : List Json) := (xs.map Json.compress) ⊆ (ys.map Json.compress)

theorem canon (a : Documents xs) (b : Documents ys) :
    Subset (Promises.unique xs) (Promises.unique ys) ↔ Within xs ys := by
  rw [unique,unique,arrays]
  constructor
  · intro sub key m
    obtain ⟨j,hit,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,seen,eq⟩ := (items_exact b).mp (sub ((items_exact a).mpr ⟨j,hit,rfl⟩))
    exact List.mem_map.mpr ⟨v,seen,(Promises.Item.document.inj eq).symm⟩
  · intro sub key m
    obtain ⟨j,hit,rfl⟩ := (items_exact a).mp m
    obtain ⟨v,seen,eq⟩ := List.mem_map.mp (sub (List.mem_map.mpr ⟨j,hit,rfl⟩))
    exact (items_exact b).mpr ⟨v,seen,congrArg Promises.Item.document eq.symm⟩

private theorem predicate (p : Requirements.Predicate) : Promises.item (toJson p) = .document (toJson p).compress := by
  cases p <;> rfl

private theorem use (u : Requirements.Use) : Promises.item (Promises.requirement u) = .document (Promises.requirement u).compress := by
  unfold Promises.requirement
  cases u.selectedBodies
  · cases u.goal <;> rfl
  · rfl

def Obligations (m : Member) (j : Json) :=
  (∃ u ∈ m.requirements, Promises.requirement u = j) ∨
  (m.signature.spawn? = some true ∧ j = toJson "spawn") ∨
  (∃ kind arg, (kind,arg) ∈ Requirements.bounds (clientSignature m.signature) ∧
    toJson (Requirements.Predicate.property kind (.var arg)) = j) ∨
  (∃ i ∈ m.abi.withoutDestinations, Promises.withoutDestinations i = j) ∨
  (∃ c ∈ m.abi.conditionalReads?.getD [], toJson c = j)

theorem obligations : j ∈ Promises.needs m ↔ Obligations m j := by
  by_cases h : m.signature.spawn? = some true <;> simp [Promises.needs,Obligations,h]

private theorem shape (h : Obligations m j) : j = toJson "spawn" ∨ Promises.item j = .document j.compress := by
  rcases h with ⟨u,_,rfl⟩|⟨_,hit⟩|⟨k,n,_,rfl⟩|⟨i,_,rfl⟩|⟨c,_,rfl⟩
  · exact .inr (use _)
  · exact .inl hit
  · exact .inr (predicate _)
  · exact .inr rfl
  · exact .inr rfl

private theorem sameKey (a : Obligations m i) (b : Obligations n j) (eq : Promises.item i = Promises.item j) :
    i.compress = j.compress := by
  rcases shape a with rfl|left <;> rcases shape b with rfl|right
  · rfl
  · rw [right] at eq; contradiction
  · rw [left] at eq; contradiction
  · exact Promises.Item.document.inj (left.symm.trans (eq.trans right))

open Promises (Need)

private theorem partition (xs : Array Json) :
    Need.partition xs =
      (.arr (xs.toList.filter (fun j => (Need.read? j).isNone)).toArray,
       (xs.toList.filterMap Need.read?).reverse) := by
  let step : Array Json × List Need → Json → Array Json × List Need := fun (a,b) j =>
    match Need.read? j with
    | none => (a.push j,b)
    | some n => (a,n :: b)
  have fold (js : List Json) (a : Array Json) (b : List Need) :
      js.foldl step (a,b) =
        ((a.toList ++ js.filter (fun j => (Need.read? j).isNone)).toArray,
         (js.filterMap Need.read?).reverse ++ b) := by
    induction js generalizing a b with
    | nil => simp
    | cons j js ih =>
      rw [List.foldl_cons]
      cases eq : Need.read? j <;> simp [step,eq,ih,List.append_assoc]
  unfold Need.partition
  rw [← Array.foldl_toList]
  change (let t := xs.toList.foldl step (#[],[]); (Json.arr t.1,t.2)) = _
  rw [fold]
  simp

/-- New obligations either keep their published spelling or follow from
    the prior typed requirements under the applicable default selections. -/
theorem Replaces.required (h : Replaces m x n y) (use : Obligations n j) :
    (∃ k, Obligations m k ∧ k.compress = j.compress) ∨
    (∃ k need, Obligations n k ∧ k.compress = j.compress ∧ Need.read? k = some need ∧
      Typed.Entails ((Promises.needs m).filterMap Need.read?) need) := by
  obtain ⟨a,b,old,cur,exact_,typed⟩ := h.requirements
  simp only [demands,unique] at old cur
  cases Json.arr.inj old
  cases Json.arr.inj cur
  simp only [partition,arrays,items,List.toList_toArray,List.mem_reverse] at exact_ typed
  obtain ⟨k,mem,key⟩ := present (obligations.mpr use)
  have hit := obligations.mp (inside mem)
  cases eq : Need.read? k with
  | none =>
    left
    have select := exact_ (List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨mem,by simp [eq]⟩,rfl⟩)
    obtain ⟨i,known,same⟩ := List.mem_map.mp select
    have prior := obligations.mp (inside (List.mem_filter.mp known).1)
    exact ⟨i,prior,(sameKey prior hit same).trans key⟩
  | some need =>
    right
    refine ⟨k,need,hit,key,eq,?_⟩
    apply Typed.Entails.trans _ (typed need (List.mem_filterMap.mpr ⟨k,mem,eq⟩))
    intro d before
    obtain ⟨i,known,read⟩ := List.mem_filterMap.mp (List.mem_reverse.mp before)
    exact Typed.member (List.mem_filterMap.mpr ⟨i,inside known,read⟩)

/-- When the compiler's storage queries justify the active type checks,
    comparing the two serialized requirement lists preserves every loan on
    the concrete substitution. Input checks can be chosen arbitrarily. -/
theorem Relaxes.loans {p : Checked} (h : Relaxes (.arr a) (.arr b)) (args : List Ty)
    (scalar : ∀ i, Need.applies (some [.scalar i]) checks → (args[i]?).any Ty.isScalar)
    (storage : ∀ i, Need.applies (some [.storage i]) checks →
      (args[i]?).any (StorageInputs.Arenas.ofChecked p).contains)
    (prior : ∀ k gs, Need.loan k gs ∈ (Need.partition a).2 → Need.applies gs checks →
      Loans.Satisfies p.records args [k]) :
    ∀ k gs, Need.loan k gs ∈ (Need.partition b).2 → Need.applies gs checks →
      Loans.Satisfies p.records args [k] := by
  obtain ⟨_,_,old,new,_,covers⟩ := h
  cases Json.arr.inj old
  cases Json.arr.inj new
  let safe := fun (i : Nat) => ∀ t, args[i]? = some t → Storage.ArenaFree p.records t
  have entitled : Typed.AllowedLoans (Need.partition a).2 checks safe := by
    refine ⟨?_,?_,?_⟩
    · intro i hit t arg
      apply Loans.scalarFree
      simpa [arg] using scalar i hit
    · intro i hit clear
      have shared := storage i hit
      cases arg : args[i]? with
      | none => simp [arg] at shared
      | some t => simp [arg,Storage.checkedFree (clear t arg)] at shared
    · intro k scope hit active
      exact prior k scope hit active k (by simp)
  intro k scope hit active
  simp only [Loans.Satisfies,List.mem_singleton,forall_eq]
  exact covers _ hit checks safe entitled active

def publicEvent (e : Effects.Event) :=
  {e with resource := Promises.external e.resource, mode := Promises.external e.mode}

def events (m : Member) : Option (List Effects.Event) :=
  if m.abi.isolated then some [] else m.abi.resourceFlow.map (·.effects)

def label (e : Effects.Event) := toJson (publicEvent e)

theorem event_fields (m : Member) : Promises.effects m = (events m).map (fun es => Promises.unique (es.map label)) := by
  unfold Promises.effects events
  cases m.abi.isolated <;> cases m.abi.resourceFlow <;> rfl

theorem event_docs (xs : List Effects.Event) : Documents (xs.map label) := by
  intro j mem
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
  rfl

theorem Replaces.events (h : Replaces m x n y) (publish : Contracts.events m = some earlier) :
    ∃ later, Contracts.events n = some later ∧
      ∀ e ∈ later, ∃ f ∈ earlier, (label f).compress = (label e).compress := by
  have sub := h.effects
  rw [event_fields,event_fields,publish] at sub
  obtain ⟨_,hit,bound⟩ := sub _ rfl
  cases pub : Contracts.events n with
  | none => rw [pub] at hit; contradiction
  | some es =>
    rw [pub] at hit
    cases Option.some.inj hit
    have inside := (canon (event_docs es) (event_docs earlier)).mp bound
    refine ⟨es,rfl,fun e m => ?_⟩
    have got := inside (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨e,m,rfl⟩,rfl⟩)
    simpa using got

end ViveProofs.Packages.Contracts
