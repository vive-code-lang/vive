-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Calls
import ViveProofs.Parser.Layout.Template.Parts

/-! A maximal bounded run specifies all cursors used in call
    detection. The same judgment locates the next row, the end of
    a permit list, and the end of an attached callee or operand. -/
namespace ViveProofs.Parser.Layout.Calls
open Vive.Surface
open Vive.Surface.Frame.Logical.Calls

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

/-- A callee follows a permission list (and optional `invoke`),
    a single invocation modifier, or begins at the first token. -/
def Callee (ts : Array Token) (i end_ head : Nat) :=
  if permission ts i then
    ∃ close, Run end_ (beforeClose ts) i close ∧
      head = if close+1 < end_ ∧ ts[close+1]!.text = "invoke" then close+2 else close+1
  else head = if ts[i]!.text = "invoke" ∨ ts[i]!.text = "isolated" then i+1 else i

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
  · rw [c]; split <;> omega

def Symbol (ts : Array Token) (i : Nat) := Vive.Surface.Frame.placeName ts[i]!.text ∨ Template.Hole ts i

theorem symbol_iff : symbol ts i ↔ Symbol ts i := by simp [symbol,Symbol,Template.hole_iff]

def Target (ts : Array Token) (i limit head : Nat) :=
  head < limit ∧ Symbol ts head ∧
    (head ≠ i ∨ reservedHead ts i limit = false)

def Initial (word : String) := suffix word = false ∧ word ∉ ["in","then"]

structure Candidate (ts : Array Token) (i limit first : Nat) : Prop where
  lead : ∃ head, Callee ts i limit head ∧ Target ts i limit head ∧ Run limit (selector ts) (head+1) first
  before : first < limit
  value : Initial ts[first]!.text

private theorem guarded {p : Prop} [Decidable p] {x : Option α} :
    (do guard p; x) = some y ↔ p ∧ x = some y := by
  by_cases yes : p <;> simp [guard,yes]
  intro impossible
  cases impossible

private theorem attempt : first? ts i limit = some j ↔
    Target ts i limit (callee ts i limit) ∧
      through limit (selector ts) (callee ts i limit + 1) = j ∧ j < limit ∧ Initial ts[j]!.text := by
  simp only [first?,guarded,Target,symbol_iff,Initial,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Option.pure_def,
    Option.some.injEq]
  simp
  constructor
  · rintro ⟨⟨fits,name⟩,word,fit,initial,rfl⟩
    exact ⟨⟨fits,name,word⟩,rfl,fit,initial⟩
  · rintro ⟨⟨fit,name,word⟩,rfl,inside,initial⟩
    exact ⟨⟨fit,name⟩,word,inside,initial,rfl⟩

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

end ViveProofs.Parser.Layout.Calls
