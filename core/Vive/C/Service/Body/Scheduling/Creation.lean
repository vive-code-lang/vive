-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Selectors

/-!
# Choices of a lane and pthread creation outcome

A schedule supplies a thread index and an independent creation
result at each turn. The search can keep the result fixed or cover
both. Packing a pair in one index lets both searches use the same
frontier and budget. Fairness applies to the lane projection.
-/
namespace Vive.C.Service.Body.Scheduling

inductive Starts where
  | fixed (value : Bool)
  | either
  deriving DecidableEq, Repr

instance : Coe Bool Starts where coe := .fixed

def Starts.select (how : Starts) (i : Nat) :=
  match how with
  | .fixed b => (i,b)
  | .either => (i / 2,i % 2 == 0)

def packed (p : Nat × Bool) := 2 * p.1 + (if p.2 then 0 else 1)

@[simp] theorem unpack (p : Nat × Bool) : Starts.either.select (packed p) = p := by
  obtain ⟨lane,b⟩ := p
  cases b <;> simp [Starts.select,packed,Nat.add_mod] <;> omega

def Starts.lanes (how : Starts) (ticks : Nat → Nat) (i : Nat) := (how.select (ticks i)).1

@[simp] theorem lanes_fixed : (Starts.fixed b).lanes ticks = ticks := rfl

@[simp] theorem lanes_either (pick : Nat → Nat × Bool) :
    Starts.either.lanes (packed ∘ pick) = Prod.fst ∘ pick := by funext i; simp [Starts.lanes]

def Task.creation? : Task → Option Fork
  | .active t g => t.fetch.bind (Scheduling.creation? g)
  | .part _ b => Scheduling.creation? .effect b
  | _ => none

/-- At label granularity a queued child can immediately run its first
    transfer. An effect turn only binds its inputs. Running workers
    consult the creation choice only at a fork. -/
def Task.mayStart : Task → Bool
  | .joined scope l r =>
    l.mayStart || r.mayStart || (scope.granularity == .label && (l.pending || r.pending))
  | t => t.creation?.isSome

private theorem initial_same {scope : Scope} (fine : scope.granularity = .effect) :
    initialChild defs before scope w right peer = initialChild defs after scope w right peer := by
  unfold initialChild
  cases scope.enter defs w right peer <;> simp only [fine]

theorem visit_same_start (task : Task) (no : task.mayStart = false) :
    visit defs i before w task = visit defs i after w task := by
  induction task generalizing i with
  | queued | blocked | done | exit => rfl
  | part t b =>
    apply label_same_start
    simpa [Task.mayStart,Task.creation?] using no
  | active t g =>
    simp only [Task.mayStart,Task.creation?,visit,active,Thread.activate] at no ⊢
    cases get : t.fetch
    · rfl
    · apply label_same_start
      simpa [get] using no
  | joined scope l r left right =>
    obtain ⟨both,pending⟩ := Bool.or_eq_false_iff.mp no
    obtain ⟨ll,rr⟩ := Bool.or_eq_false_iff.mp both
    cases kind : scope.granularity with
    | label =>
      simp [kind] at pending
      simp only [visit,pending.1,pending.2,Bool.false_eq_true,if_false,left ll,right rr]
    | effect =>
      simp only [visit,initial_same (before := before) (after := after) kind,left ll,right rr]

theorem Task.no_site (task : Task) (no : task.mayStart = false) :
    (task.locate path).bind Task.creation? = none := by
  induction task generalizing path with
  | joined scope l r left right =>
    cases path with
    | nil => rfl
    | cons side tail =>
      have both := Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp no).1
      cases side <;> first | exact left both.1 | exact right both.2
  | active | part =>
    cases path <;> first | rfl | (simpa [Task.mayStart,Task.locate] using no)
  | queued | done | exit | blocked => cases path <;> rfl

/-- Keep both creation outcomes only when a worker can read the choice. -/
def Task.representativeStart (t : Task) (b : Bool) := if t.mayStart then b else true

def Task.checkStarts (t : Task) (test : Bool → Bool) :=
  test true && (!t.mayStart || test false)

theorem Task.checked_start (ok : Task.checkStarts t test) (b : Bool) : test (Task.representativeStart t b) = true := by
  cases ready : t.mayStart <;> cases b <;> simp_all [checkStarts,representativeStart]

theorem visit_start (task : Task) :
    visit defs i (task.representativeStart b) w task = visit defs i b w task := by
  cases ready : task.mayStart
  · exact visit_same_start _ ready
  · simp only [Task.representativeStart,ready,if_true]

def Starts.indices (how : Starts) (t : Task) :=
  match how with
  | .fixed _ => t.selectors
  | .either =>
    if t.mayStart then t.selectors.flatMap fun i => [packed (i,true),packed (i,false)]
    else t.selectors.map fun i => packed (i,true)

def look (defs : Definitions) (how : Starts) (s : State) (tick : Nat) :=
  let choice := how.select tick
  visit defs choice.1 choice.2 s.2 s.1

theorem selection (how : Starts) (s : State) (i : Nat) :
    ∃ k ∈ how.indices s.1, look defs how s k = look defs how s i := by
  cases how with
  | fixed b => exact representative (defs := defs) (started := b) (w := s.2) s.1 i
  | either =>
    let j := (Starts.either.select i).1
    let b := (Starts.either.select i).2
    obtain ⟨k,mem,seen⟩ := representative (defs := defs) (started := b) (w := s.2) s.1 j
    refine ⟨packed (k,s.1.representativeStart b),?_,?_⟩
    · cases opens : s.1.mayStart
      · simp only [Starts.indices,Task.representativeStart,opens,Bool.false_eq_true,if_false]
        exact List.mem_map.mpr ⟨k,mem,rfl⟩
      · simp only [Starts.indices,Task.representativeStart,opens,if_true]
        exact List.mem_flatMap.mpr ⟨k,mem,by cases b <;> simp⟩
    · simpa only [look,unpack,visit_start] using seen

end Vive.C.Service.Body.Scheduling
