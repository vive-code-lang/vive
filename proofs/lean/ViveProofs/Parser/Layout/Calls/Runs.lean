-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Calls
import ViveProofs.Parser.Layout.Template.Parts

/-! A maximal bounded run specifies all cursors used in call
    detection. The same judgment locates the next row, the end of
    a permit list, and the end of an attached callee or operand. -/
namespace ViveProofs.Parser.Layout.Calls
open Vive.Surface hiding take
open Vive.Surface.Frame.Logical.Calls

attribute [local simp] Std.HashSet.mem_iff_contains

structure Run (limit : Nat) (accept : Nat → Bool) (i j : Nat) : Prop where
  start : i ≤ j
  bound : j ≤ limit
  accepts : ∀ k, i ≤ k → k < j → accept k
  stop : j = limit ∨ accept j = false

theorem Run.unique (a : Run limit take i j) (b : Run limit take i k) : j=k := by
  have bound {j k} (a : Run limit take i j) (b : Run limit take i k) : k ≤ j := by
    by_cases shorter : j < k
    · have last := b.bound
      rcases a.stop with limit | no
      · omega
      · have yes := b.accepts _ a.start shorter
        rw [no] at yes
        contradiction
    · omega
  exact Nat.le_antisymm (bound b a) (bound a b)

private theorem ran (fit : i ≤ limit) : Run limit take i (through limit take i) := by
  rw [through]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i advance
    have tail := ran (i:=i+1) (take:=take) advance.1
    refine ⟨Nat.le_trans (Nat.le_succ _) tail.start,tail.bound,?_,tail.stop⟩
    intro k low high
    by_cases here : k=i
    · subst k; exact advance.2
    · exact tail.accepts _ (by omega) high
  · rename_i done
    refine ⟨Nat.le_refl _,fit,by intros; omega,?_⟩
    by_cases same : i=limit
    · exact .inl same
    · exact .inr (Bool.eq_false_iff.mpr fun yes => done ⟨by omega,yes⟩)
termination_by limit-i

theorem through_iff (fit : i ≤ limit) : through limit take i = j ↔ Run limit take i j :=
  ⟨fun eq => eq ▸ ran fit,(ran fit).unique⟩

def permission (ts : Array Token) (i : Nat) := ts[i]!.text == "permit" && ts[i+1]!.text == "["

/-- A marked call can have a permission list or an isolation policy
    before `invoke`. Otherwise the first token begins the target. -/
def Callee (ts : Array Token) (i end_ head : Nat) :=
  if permission ts i then
    ∃ close, Run end_ (beforeClose ts) i close ∧
      head = if close+1 < end_ ∧ ts[close+1]!.text = "invoke" then close+2 else i
  else
    let policy := if ts[i]!.text = "isolated" then i+1 else i
    head = if policy < end_ ∧ ts[policy]!.text = "invoke" then policy+1 else i

theorem callee_iff (fit : i ≤ limit) : callee ts i limit = head ↔ Callee ts i limit head := by
  simp only [Callee,permission,callee,←through_iff fit,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,decide_eq_true_eq]
  split <;> simp [eq_comm,Nat.add_assoc]

theorem Callee.start (c : Callee ts i limit h) : i ≤ h := by
  unfold Callee at c
  split at c
  · obtain ⟨_,r,rfl⟩ := c
    have start := r.start
    split <;> omega
  · by_cases h : ts[i]!.text = "isolated" <;> simp only [h, ↓reduceIte] at c <;> rw [c] <;> split <;> omega

def Symbol (ts : Array Token) (i : Nat) :=
  Frame.Template.namePart Frame.placeWord ts[i]! ∨ Template.Hole ts i

theorem symbol_iff : symbol ts i ↔ Symbol ts i := by simp [symbol,Symbol,Template.hole_iff]

def Target (ts : Array Token) (i limit head : Nat) :=
  head < limit ∧ Symbol ts head ∧
    if head = i then ts[i]!.text ∉ Frame.Logical.Calls.reserved ∧
      (Frame.Logical.viewInitializer? ts i).isSome = false ∧ editHead ts i limit = false
    else ts[head]!.text ≠ "parallel"

def Initial (word : String) := suffix word = false ∧ word ∉ ["in","then"]

abbrev targetPart (ts : Array Token) (head limit : Nat) := selector ts (invokedTypes? ts head limit)

structure Candidate (ts : Array Token) (i limit first : Nat) : Prop where
  lead : ∃ head, Callee ts i limit head ∧ Target ts i limit head ∧ Run limit (targetPart ts head limit) (head+1) first
  before : first < limit
  value : Initial ts[first]!.text

private theorem guarded {p : Prop} [Decidable p] {x : Option α} :
    (do guard p; x) = some y ↔ p ∧ x = some y := by
  by_cases yes : p <;> simp [guard,yes]
  intro impossible
  cases impossible

private theorem attempt : first? ts i limit = some j ↔
    Target ts i limit (callee ts i limit) ∧
      through limit (targetPart ts (callee ts i limit) limit) (callee ts i limit + 1) = j ∧ j < limit ∧ Initial ts[j]!.text := by
  simp only [first?,guarded,Option.pure_def,Option.some.injEq]
  by_cases bare : callee ts i limit = i <;>
    by_cases hit : through limit (targetPart ts (callee ts i limit) limit) (callee ts i limit + 1) = j <;>
    simp_all [targetPart,Target,Initial,nameHead,symbol_iff,and_assoc]

theorem first_iff (fit : i ≤ limit) : first? ts i limit = some j ↔ Candidate ts i limit j := by
  rw [attempt]
  constructor
  · rintro ⟨head,found,inside,word⟩
    exact ⟨⟨_,(callee_iff fit).mp rfl,head,(through_iff head.1).mp found⟩,inside,word⟩
  · rintro ⟨⟨_,callee,target,run⟩,inside,word⟩
    rw [(callee_iff fit).mpr callee]
    exact ⟨target,(through_iff target.1).mpr run,inside,word⟩

theorem Candidate.positive (c : Candidate ts i limit j) : i < j := by
  obtain ⟨_,head,_,run⟩ := c.lead
  have n := head.start
  have p := run.start
  omega

theorem Candidate.after_types (c : Candidate ts i limit j)
    (types : invokedTypes? ts (callee ts i limit) limit = some (opener,stop)) : stop ≤ j := by
  obtain ⟨head,policy,_,run⟩ := c.lead
  rw [(callee_iff (Nat.le_of_lt (Nat.lt_trans c.positive c.before))).mpr policy] at types
  have skipped := run.stop.resolve_left (Nat.ne_of_lt c.before)
  simp [targetPart,selector,types] at skipped
  exact skipped.1

structure Names (ts : Array Token) (i limit stop : Nat) : Prop where
  first : Symbol ts i
  ordinary : ts[i]!.text ∉ Frame.Logical.Calls.reserved
  separate : (Frame.Logical.viewInitializer? ts i).isSome = false
  names : Run limit (namePart ts) i stop
  multiple : i+1 < stop
  before : stop < limit
  marker : ts[stop]!.text ∈ ["=",":="]

private theorem destination_iff (fit : i ≤ limit) : Names ts i limit stop ↔
    nameHead ts i ∧ through limit (namePart ts) (i+1) = stop ∧
      (i+1 < stop && stop < limit && ["=",":="].contains ts[stop]!.text) := by
  have shift (first : Symbol ts i) (inside : i < limit) :
      through limit (namePart ts) i = through limit (namePart ts) (i+1) := by
    rw [through,if_pos (by simp [inside,namePart,symbol_iff.mpr first])]
  simp only [nameHead,Bool.and_eq_true,symbol_iff,Bool.not_eq_true',List.contains_iff_mem,decide_eq_true_eq]
  constructor
  · rintro ⟨first,ordinary,separate,run,multiple,before,marker⟩
    rw [←shift first (by omega),(through_iff fit).mpr run]
    exact ⟨⟨⟨first,by simpa using ordinary⟩,separate⟩,rfl,⟨multiple,before⟩,marker⟩
  · rintro ⟨⟨⟨first,ordinary⟩,separate⟩,rfl,⟨multiple,before⟩,marker⟩
    exact ⟨first,by simpa using ordinary,separate,(through_iff fit).mp (shift first (by omega)),multiple,before,marker⟩

inductive ListHead (ts : Array Token) (i limit : Nat) : Group → Prop where
  | names (names : Names ts i limit stop) : ListHead ts i limit ⟨i,stop,false⟩
  | call (none : ∀ stop, ¬Names ts i limit stop) (args : Candidate ts i limit first) :
      ListHead ts i limit ⟨first,limit,true⟩

theorem group_iff (fit : i ≤ limit) : group? ts i limit = some g ↔ ListHead ts i limit g := by
  let stop := through limit (namePart ts) (i+1)
  let marker := i+1 < stop && stop < limit && ["=",":="].contains ts[stop]!.text
  have hit (j) : Names ts i limit j ↔ stop = j ∧ (nameHead ts i && marker) := by
    rw [destination_iff fit]
    by_cases eq : stop = j <;> simp_all [stop,marker]
  have choose : group? ts i limit = if nameHead ts i && marker then some ⟨i,stop,false⟩
      else (first? ts i limit).map fun j => ⟨j,limit,true⟩ := by
    by_cases name : nameHead ts i <;> simp [group?,name,marker,stop]
  rw [choose]
  constructor
  · split <;> rename_i guard
    · intro found
      exact Option.some.inj found ▸ .names ((hit stop).mpr ⟨rfl,guard⟩)
    · intro found
      obtain ⟨j,first,rfl⟩ := Option.map_eq_some.mp found
      exact .call (fun k h => guard ((hit k).mp h).2) ((first_iff fit).mp first)
  · intro list
    cases list <;> simp_all [←first_iff fit]

theorem ListHead.bounds (h : ListHead ts i limit g) : i ≤ g.first ∧ g.first < g.limit ∧ g.limit ≤ limit := by
  cases h with
  | names x =>
    have a := x.multiple
    have b := x.before
    dsimp
    omega
  | call _ c => exact ⟨Nat.le_of_lt c.positive,c.before,Nat.le_refl _⟩

theorem ListHead.initial (h : ListHead ts i limit g) : (g.call && suffix ts[g.first]!.text) = false := by
  cases h with
  | names => rfl
  | call _ c => exact c.value.1

end ViveProofs.Parser.Layout.Calls
