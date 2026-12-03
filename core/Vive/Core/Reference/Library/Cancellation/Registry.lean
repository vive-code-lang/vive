-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Cancellation.Requests

/-! An atomic provider's cancellation cells, indexed by handle.
    A live cell has one reference plus its additional clones. A reused
    handle after final release denotes a new cell. -/
namespace Vive.Core.Reference.Library.Cancellation

structure Token where
  clones : Nat
  bits : UInt64
  deriving Repr, DecidableEq

abbrev Registry := Key → Option Token

def put (s : Registry) (key : Key) (t : Option Token) : Registry :=
  fun k => if k = key then t else s k

def retain (t : Token) := {t with clones := t.clones + 1}
def signal (t : Token) := {t with bits := 1}

def release : Token → Option Token
  | ⟨0,_⟩ => none
  | ⟨n+1,r⟩ => some ⟨n,r⟩

inductive Change (s : Registry) : Event → Registry → Prop
  | refused : Change s (.created none) s
  | created (free : s k = none) : Change s (.created (some k)) (put s k (some ⟨0,0⟩))
  | cloned (live : s k = some t) : Change s (.cloned k) (put s k (some (retain t)))
  | set (live : s k = some t) : Change s (.set k) (put s k (some (signal t)))
  | load (live : s k = some t) : Change s (.load k t.bits) s
  | released (live : s k = some t) : Change s (.released k) (put s k (release t))

inductive History : Registry → List Event → Registry → Prop
  | nil : History s [] s
  | step (move : Change s op t) (more : History t rest last) : History s (op::rest) last

theorem History.split (h : History s (xs ++ ys) t) : ∃ u, History s xs u ∧ History u ys t := by
  induction xs generalizing s with
  | nil => exact ⟨s,.nil,h⟩
  | cons _ _ ih =>
    cases h with | step op more =>
    obtain ⟨u,left,right⟩ := ih more
    exact ⟨u,.step op left,right⟩

def count (s : Registry) (k : Key) := (s k).elim 0 (fun x => x.clones+1)

def issues (k : Key) : Event → Nat
  | .created (some key) | .cloned key => if k = key then 1 else 0
  | _ => 0

def releases (k : Key) : Event → Nat
  | .released key => if k = key then 1 else 0
  | _ => 0

theorem Change.balance (h : Change s op t) (key : Key) :
    count t key + releases key op = count s key + issues key op := by
  cases h with
  | refused | load => rfl
  | @released k t live =>
    obtain ⟨n,b⟩ := t
    cases n <;> by_cases eq : key = k <;> simp [count,put,eq,live,release,issues,releases]
  | @created k pre | @cloned k _ pre | @set k _ pre =>
    by_cases eq : key = k <;> simp [count,put,eq,pre,retain,signal,issues,releases]

theorem History.balance (h : History s xs t) (key : Key) :
    count t key + (xs.map (releases key)).sum = count s key + (xs.map (issues key)).sum := by
  induction h with
  | nil => rfl
  | step op _ ih =>
    have := op.balance key
    simp only [List.map_cons,List.sum_cons]
    omega

private def Set (s : Registry) (k : Key) := ∀ t ∈ s k, t.bits = 1

private theorem Change.set_now (h : Change s (.set k) t) : Set t k := by
  cases h
  simp [Set,put,signal]

private theorem Change.persists (h : Change s op t) (set : Set s key) (same : op ≠ .created (some key)) :
    Set t key := by
  cases h with
  | refused | load => exact set
  | @created k pre =>
    have ne : key ≠ k := by rintro rfl; contradiction
    simpa only [Set,put,if_neg ne] using set
  | @cloned k v live | @set k v live | @released k v live =>
    by_cases eq : key = k
    · subst k
      have on := set v live
      obtain ⟨n,r⟩ := v
      cases n <;> simp_all [Set,put,retain,signal,release]
    · simpa only [Set,put,if_neg eq] using set

private theorem Change.one (h : Change s (.load k n) t) (set : Set s k) : n = 1 := by
  cases h with
  | load live => exact set _ live

private theorem loaded (h : History s xs t) (set : Set s key)
    (same : Event.created (some key) ∉ xs) (read_ : Event.load key n ∈ xs) : n = 1 := by
  induction h with
  | nil => contradiction
  | step move tail ih =>
    rcases List.mem_cons.mp read_ with rfl | rest
    · exact move.one set
    · simp only [List.mem_cons,not_or] at same
      exact ih (move.persists set (Ne.symm same.1)) same.2 rest

/-- Requests latch for the lifetime of a cell. Intermediate clones,
    releases and operations on other tokens may occur in any order. -/
theorem History.monotone (h : History s (xs ++ .set key :: ys ++ .load key n :: rest) t)
    (same : Event.created (some key) ∉ ys) : n = 1 := by
  have history : History s (xs ++ (.set key :: ((ys ++ [.load key n]) ++ rest))) t := by
    simpa [List.append_assoc] using h
  obtain ⟨_,_,suffix_⟩ := history.split
  cases suffix_ with
  | step set tail =>
    obtain ⟨_,between,_⟩ := History.split (xs := ys ++ [Event.load key n]) tail
    exact loaded between set.set_now (by simp [same]) (by simp)

end Vive.Core.Reference.Library.Cancellation
