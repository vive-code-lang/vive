-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Shared.Ordering.Counts

/-! A close reads from a prefix of the share count’s modification order. Acquiring a share from zero requires the unique root. Those increments happen before this root’s later close, so write-read coherence includes them in the observed prefix. Every count modification after initialization is an RMW. Thus the observed prefix ends in the release sequence of each of its release heads. An acquire load that reads zero sees every earlier release and proves that the current cell is quiescent. -/
namespace Vive.C.Sync.Shared.Ordering

def after_ : UInt64 → List RMW → UInt64
  | n,[] => n
  | _,x::xs => after_ x.new xs

theorem Updates.end_ (h : Updates n xs k) : after_ n xs = k := by
  induction h <;> first | rfl | assumption

/-- The observed count is `after_ initial before`. The remaining
    modifications precede the close in the chosen execution but
    can lie beyond the value selected by the acquire load. -/
structure Observation (before rest : List RMW) (hb : Nat → Prop) : Prop where
  root : ∀ i, (before++rest)[i]? = some (inc 0) → hb i
  coherence : ∀ i, hb i → i < before.length
  sequence : ∀ i w, before[i]? = some w → w.order.releases → hb i

theorem Observation.terminal (o : Observation before rest hb) (tail : Updates 0 rest k) : rest = [] ∧ k = 0 := by
  cases tail with
  | nil => exact ⟨rfl,rfl⟩
  | release own _ => exact (own rfl).elim
  | acquire fit more =>
    have before_ := o.root before.length (by simp)
    exact (Nat.lt_irrefl _ (o.coherence _ before_)).elim

def Released (xs : List RMW) (hb : Nat → Prop) := ∀ i w, xs[i]? = some w → w.order.releases → hb i

theorem Observation.zero (o : Observation before rest hb) (hist : Updates initial (before++rest) k)
    (read_ : after_ initial before = 0) : k = 0 ∧ Released (before++rest) hb := by
  obtain ⟨n,init,tail⟩ := hist.split
  rw [←init.end_,read_] at tail
  obtain ⟨rfl,terminal⟩ := o.terminal tail
  exact ⟨terminal,by simpa only [Released,List.append_nil] using o.sequence⟩

/-- A read-from witness over the actual parsed count history supplies
    the local well-definedness premise of the close interpreter. -/
theorem Lifetime.close (history : Lifetime text key h events k) (lib : Checked text)
    (live : Live h) (first_ : h key = some c) (last : k key = some d)
    (split_ : mods key events = before ++ rest) (order : Observation before rest hb) :
    Ready k (.close key (some (after_ c.count before))) := by
  have u := history.writes lib live first_ last
  rw [split_] at u
  exact .close last (fun zero => (order.zero u zero).1)

theorem Lifetime.acquires (history : Lifetime text key h events k) (lib : Checked text)
    (live : Live h) (first_ : h key = some c) (last : k key = some d)
    (split_ : mods key events = before ++ rest) (order : Observation before rest hb)
    (read_ : after_ c.count before = 0) :
    d.count = 0 ∧ Released (mods key events) hb ∧
      Shared.run text k (.close key (some (after_ c.count before))) =
        some ⟨put k key none,.value d.payload,[.count key .acquire 0 none,.get key d.payload,.destroy key,.free key]⟩ := by
  have u := history.writes lib live first_ last
  rw [split_] at u ⊢
  obtain ⟨zero,visible⟩ := order.zero u read_
  exact ⟨zero,visible,by simp [lib.run,Code.eval,Request.op,Op.expected,closed,read_,last]⟩

end Vive.C.Sync.Shared.Ordering
