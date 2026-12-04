-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Shared.Transition

/-! The count modification order for one allocation lifetime. The sequence contains exactly the relaxed increments and release decrements on that object. Loads, descriptor accesses and operations on other cells contribute no modification. This projection is derived from classified executions of the parsed provider. -/
namespace Vive.C.Sync.Shared.Ordering

structure RMW where
  order : Order
  old : UInt64
  new : UInt64
  deriving Repr, DecidableEq

def inc (n : UInt64) : RMW := ⟨.relaxed,n,n+1⟩
def dec (n : UInt64) : RMW := ⟨.release,n,n-1⟩

def write? (i : Key) : Event α → Option RMW
  | .count key order old (some new) => if key = i then some ⟨order,old,new⟩ else none
  | _ => none

def mods (i : Key) (es : List (Event α)) := es.filterMap (write? i)

inductive Updates : UInt64 → List RMW → UInt64 → Prop
  | nil : Updates n [] n
  | acquire (fits : n.toNat+1 < 2^64) (tail : Updates (n+1) es last) : Updates n (inc n::es) last
  | release (owns : n ≠ 0) (tail : Updates (n-1) es last) : Updates n (dec n::es) last

theorem Updates.append (a : Updates n xs m) (b : Updates m ys k) : Updates n (xs++ys) k := by
  induction a with
  | nil => exact b
  | acquire fit _ ih => exact .acquire fit (ih b)
  | release own _ ih => exact .release own (ih b)

theorem Updates.split (hist : Updates n (xs++ys) k) : ∃ m, Updates n xs m ∧ Updates m ys k := by
  induction xs generalizing n with
  | nil => exact ⟨n,.nil,hist⟩
  | cons h t ih =>
    cases hist with
    | acquire fit rest => obtain ⟨m,p,q⟩ := ih rest; exact ⟨m,.acquire fit p,q⟩
    | release own rest => obtain ⟨m,p,q⟩ := ih rest; exact ⟨m,.release own p,q⟩

private theorem same {h : Heap α} (got : h i = some (a : Cell α)) (post : h i = some b) : Updates a.count [] b.count := by
  cases Option.some.inj (got.symm.trans post)
  exact .nil

theorem updates {h : Heap α} (s : Transition h q out) (got : h i = some a) (post : out.heap i = some b) :
    Updates a.count (mods i out.events) b.count := by
  cases s <;> try exact same got post
  case create k _ fresh _ =>
    by_cases eq : i = k
    · subst i; rw [fresh] at got; cases got
    · exact same got (by simpa [put,eq] using post)
  case close k _ _ _ _ _ _ =>
    by_cases eq : i = k
    · simp [put,eq] at post
    · exact same got (by simpa [put,eq] using post)
  case took k _ _ _ at_ _ _ | unlocked k _ _ _ at_ _ =>
    by_cases eq : i = k
    · subst i
      simp [put] at post
      cases Option.some.inj (got.symm.trans at_)
      cases post
      exact .nil
    · exact same got (by simpa [put,eq] using post)
  case retain k _ at_ fits | release k _ at_ fits _ =>
    by_cases eq : i = k
    · subst i
      simp [put] at post
      cases Option.some.inj (got.symm.trans at_)
      cases post
      simp [mods,write?]
      first | exact .acquire fits .nil | exact .release fits .nil
    · simp only [mods,List.filterMap_cons,write?,if_neg (Ne.symm eq),List.filterMap_nil]
      exact same got (by simpa [put,eq] using post)

inductive Lifetime (text : String) (i : Key) : Heap α → List (Event α) → Heap α → Prop where
  | empty : Lifetime text i h [] h
  | step (ready : Ready h q) (ran : Shared.run text h q = some out) (alive : out.heap i = some c)
      (more : Lifetime text i out.heap es k) : Lifetime text i h (out.events ++ es) k

theorem Lifetime.writes (hist : Lifetime text i h events k) (lib : Checked text)
    (live : Live h) (first_ : h i = some c) (last : k i = some d) :
    Updates c.count (mods i events) d.count := by
  induction hist generalizing c with
  | empty => exact same first_ last
  | step ready ran alive _ ih =>
    have trans := lib.step live ready ran
    have a := updates trans first_ alive
    have b := ih (trans.live live) alive last
    simpa only [mods,List.filterMap_append] using a.append b

end Vive.C.Sync.Shared.Ordering
