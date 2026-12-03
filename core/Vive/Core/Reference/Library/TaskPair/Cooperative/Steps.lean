-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Cooperative.Linked
import Vive.Core.Reference.Library.TaskPair.Posted

/-! Token loads observe the current bits and a request stores
    one. These are the operations between the pair's clone
    and its matching release. -/
namespace Vive.Core.Reference.Library.TaskPair.Cooperative

open TaskGroup.Scheduled (Mark Effects)
open Cancellation (Registry put)
open Vive.Memory (Interleave)
variable {id_ a b : UInt64} {before after : Registry} {pair_ : Pair p q}

def read (key w : UInt64) := Mark.atomic (.load key w)
def set (key : UInt64) := Mark.atomic (.set key)

inductive Action (key : UInt64) : Mark → Prop where
  | read (w : UInt64) : Action key (read key w)
  | set : Action key (set key)

def Actions (key : UInt64) (xs : List Mark) := ∀ x ∈ xs, Action key x

theorem Actions.request : Actions id_ (TaskPair.request id_ ok) := by
  cases ok <;> simp [TaskPair.request,Actions]
  exact .set

theorem Checks.actions (h : Checks id_ a xs) : Actions id_ xs := by
  cases h with
  | ready => simp [Actions]
  | observed _ =>
    intro x mem
    rcases List.mem_append.mp mem with zero_ | last
    · have := (List.mem_replicate.mp zero_).2; subst x; exact .read 0
    · cases List.mem_singleton.mp last; exact .read _

theorem Checks.merged (h : Checks id_ y xs)
    (both : Interleave (request id_ left) (xs ++ request id_ right) log) : Actions id_ log := by
  intro x mem
  rcases both.mem_source mem with l|r
  · exact Actions.request x l
  · rcases List.mem_append.mp r with one|two
    · exact h.actions x one
    · exact Actions.request x two

inductive Steps (key : UInt64) : UInt64 → List Mark → UInt64 → Prop where
  | nil : Steps key f [] f
  | read (next : Steps key w xs z) : Steps key w (read key w::xs) z
  | set (next : Steps key 1 xs z) : Steps key flag (set key::xs) z

def states (r : Registry) (key : UInt64) (clones : Nat) (bits : UInt64) := put r key (some ⟨clones,bits⟩)

@[simp] theorem states_at : states before id_ n bits id_ = some ⟨n,bits⟩ := by simp [states,put]

theorem restore (old : before id_ = some ⟨n,bits⟩) : states before id_ n bits = before := by
  funext i
  by_cases pos : i = id_ <;> simp [states,put,pos,old]

private theorem head (t : Effects m (wrap before) (.atomic e::xs) n (wrap after)) :
    ∃ r, Cancellation.Change before e r ∧ Effects m (wrap r) xs n (wrap after) := by
  cases t with | step op rest =>
  cases op with | atomic sent => exact ⟨_,sent,rest⟩

private theorem read_eq {next : Registry} (op : Cancellation.Change (states before id_ refs flag) (.load id_ w) next) :
    w = flag ∧ next = states before id_ refs flag := by
  generalize eq : Cancellation.Event.load _ _ = ev at op
  cases op <;> cases eq
  rename_i live
  simp only [states_at,Option.some.injEq] at live
  rw [←live]
  exact ⟨rfl,rfl⟩

private theorem stream (log : List Mark) (only : Actions id_ log)
    (flow : Effects m (wrap (states before id_ (refs+1) bits)) (log ++ [.atomic (.released id_)]) n (wrap after)) :
    ∃ final_, Steps id_ bits log final_ ∧ n = m ∧ after = states before id_ refs final_ := by
  induction log generalizing bits with
  | nil =>
    obtain ⟨_,released,last⟩ := head flow
    cases released with | released live =>
    simp only [states_at,Option.some.injEq] at live
    rw [←live] at last
    simp only [states,Cancellation.release,TaskGroup.put_twice] at last
    cases last
    exact ⟨_,.nil,rfl,rfl⟩
  | cons x log ih =>
    have next : Actions id_ log := fun _ mem => only _ (.tail _ mem)
    cases only x (.head _) with
    | read w =>
      obtain ⟨_,action,tail⟩ := head flow
      obtain ⟨rfl,rfl⟩ := read_eq action
      obtain ⟨_,reads,eq,last⟩ := ih next tail
      exact ⟨_,.read reads,eq,last⟩
    | set =>
      obtain ⟨_,signal,tail⟩ := head flow
      cases signal with | set live =>
      simp only [states_at,Option.some.injEq] at live
      rw [←live] at tail
      simp only [states,Cancellation.signal,TaskGroup.put_twice] at tail
      obtain ⟨_,steps,eq,last⟩ := ih next tail
      exact ⟨_,.set steps,eq,last⟩

theorem enclosed (held : before id_ = some ⟨refs,bits⟩) (events : Actions id_ xs)
    (flow : Effects m (wrap before) (scope id_ xs id_) n (wrap after)) :
    ∃ final_, Steps id_ bits xs final_ ∧ n = m ∧ after = states before id_ refs final_ := by
  obtain ⟨_,cloned,tail⟩ := head flow
  cases cloned with | cloned live =>
  rw [held] at live
  cases live
  exact stream xs events tail

end Vive.Core.Reference.Library.TaskPair.Cooperative
