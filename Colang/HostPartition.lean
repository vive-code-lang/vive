import Colang.IndexGrants

namespace Colang.HostPartition

open Colang.Memory

/-- Registers of the worker's for loop. The same selectors render its C header
    and define the sequence of job indices here. -/
inductive Reg where | lane | workers | count

def Reg.value (lane workers count : Nat) : Reg → Nat
  | .lane => lane
  | .workers => workers
  | .count => count

def Reg.c : Reg → String
  | .lane => "w->id"
  | .workers => "w->stride"
  | .count => "w->count"

structure Schedule where
  first : Reg
  limit : Reg
  step : Reg

def strided : Schedule := ⟨.lane, .count, .workers⟩

def Schedule.header (s : Schedule) : String :=
  s!"for (size_t i = {s.first.c}; i < {s.limit.c}; i += {s.step.c})"

def Schedule.visits (s : Schedule) (lane workers count i : Nat) : Prop :=
  let reg := Reg.value lane workers count
  i < reg s.limit ∧ ∃ k, i = reg s.first + k * reg s.step

theorem visits_iff (laneOk : lane < workers) :
    strided.visits lane workers count i ↔ i < count ∧ i % workers = lane := by
  change (i < count ∧ ∃ k, i = lane + k * workers) ↔ _
  constructor
  · rintro ⟨bound, k, rfl⟩
    exact ⟨bound, by simp [Nat.mod_eq_of_lt laneOk]⟩
  · rintro ⟨bound, remainder⟩
    exact ⟨bound, i / workers,
      by simpa only [← remainder, Nat.mul_comm (i / workers)] using (Nat.mod_add_div i workers).symm⟩

theorem every_job (positive : 0 < workers) (hi : i < count) :
    strided.visits (i % workers) workers count i :=
  (visits_iff (Nat.mod_lt i positive)).mpr ⟨hi, rfl⟩

theorem unique_iteration (positive : 0 < workers)
    (same : lane + k * workers = lane + j * workers) : k = j :=
  Nat.eq_of_mul_eq_mul_right positive (Nat.add_left_cancel same)

/-- The count was decoded from a uint32_t, and allocating the worker table
    checked at least eight bytes per worker. Even the loop's final step fits. -/
theorem increment_fits (valid : i < count) (countWord : count < 2^32) (team : 8 * workers < 2^64) :
    i + workers < 2^64 := by omega

/-- The job parser stores the old prefix and advances by this job's capacity. -/
inductive Field where | prefixWords | capacity

def Field.value (base cap : Nat) : Field → Nat
  | .prefixWords => base
  | .capacity => cap

def Field.c : Field → String
  | .prefixWords => "slot_count"
  | .capacity => "j->capacity"

structure Assignment where
  first : Field
  advance : Field

def packed : Assignment := ⟨.prefixWords, .capacity⟩

/-- Offsets have eight bytes per entry under the measured ABI. -/
def Assignment.ranges (p : Assignment) (alloc : Nat) (base : Nat) : List Nat → List Span
  | [] => []
  | cap :: caps =>
    ⟨alloc, 8 * p.first.value base cap, 8 * cap⟩ ::
      p.ranges alloc (base + p.advance.value base cap) caps

private theorem range_length (alloc base : Nat) (caps : List Nat) :
    (packed.ranges alloc base caps).length = caps.length := by
  induction caps generalizing base with
  | nil => rfl
  | cons cap tail ih => simp [Assignment.ranges, ih]

private theorem bounds (caps : List Nat) (base alloc : Nat) (span : Span)
    (member : span ∈ packed.ranges alloc base caps) :
    span.alloc = alloc ∧ 8 * base ≤ span.start ∧ span.start + span.len ≤ 8 * (base + caps.sum) := by
  induction caps generalizing base with
  | nil => simp [Assignment.ranges] at member
  | cons cap tail ih =>
    simp only [packed, Assignment.ranges, Field.value, List.mem_cons] at member
    simp only [List.sum_cons]
    rcases member with rfl | member
    · dsimp; omega
    · have := ih _ member
      omega

private theorem ranges_separate (alloc base : Nat) (caps : List Nat) :
    (packed.ranges alloc base caps).Pairwise Span.disjoint := by
  induction caps generalizing base with
  | nil => exact .nil
  | cons cap tail ih =>
    refine .cons (fun span member => ?_) (ih (base + cap))
    have bound := (bounds tail (base + cap) alloc span member).2.1
    apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
    change 8 * base + 8 * cap ≤ span.start
    omega

private theorem range_at (alloc base : Nat) (caps : List Nat) (i : Nat) (hi : i < caps.length) :
    (packed.ranges alloc base caps)[i]'((range_length ..).symm ▸ hi) =
      ⟨alloc, 8 * (base + (caps.take i).sum), 8 * caps[i]⟩ := by
  induction caps generalizing base i with
  | nil => simp at hi
  | cons cap caps ih =>
    cases i with
    | zero => simp [packed, Assignment.ranges, Field.value]
    | succ i =>
      have bound : i < caps.length := by simpa using hi
      simpa [Assignment.ranges, Field.value, packed, Nat.add_assoc] using ih (base + cap) i bound

/-- Each job has a distinct row for status, written count and stop offset.
    Its header list occupies the checked interval in the packed slots array. -/
structure Storage where
  image : Span
  jobs : Nat
  slots : Nat
  rowBytes : Nat

def Storage.separate (h : Storage) : Prop :=
  h.image.alloc ≠ h.jobs ∧ h.image.alloc ≠ h.slots ∧ h.jobs ≠ h.slots

def offsets (caps : List Nat) (alloc : Nat) (i : Fin caps.length) : Span :=
  (packed.ranges alloc 0 caps)[i.val]'((range_length ..).symm ▸ i.isLt)

theorem exact_offsets (caps : List Nat) (alloc : Nat) (i : Fin caps.length) :
    offsets caps alloc i = ⟨alloc, 8 * (caps.take i.val).sum, 8 * caps[i.val]⟩ := by
  simpa [offsets] using range_at alloc 0 caps i.val i.isLt

theorem offsets_fit (caps : List Nat) (alloc : Nat) (i : Fin caps.length) :
    (offsets caps alloc i).within ⟨alloc, 0, 8 * caps.sum⟩ := by
  have ok := bounds caps 0 alloc (offsets caps alloc i) (List.getElem_mem _)
  simpa [Span.within] using ok

private theorem symm {a b : Span} (h : a.disjoint b) : b.disjoint a :=
  Span.disjoint_iff.mpr fun _ _ hi hj => (Span.disjoint_addr_ne h hj hi).symm

private theorem offset_sep (caps : List Nat) (alloc : Nat) {i j : Fin caps.length} (ne : i ≠ j) :
    (offsets caps alloc i).disjoint (offsets caps alloc j) := by
  have sep := List.pairwise_iff_getElem.mp (ranges_separate alloc 0 caps)
  rcases Nat.lt_or_gt_of_ne (show i.val ≠ j.val from fun h => ne (Fin.ext h)) with lt | gt
  · exact sep _ _ _ _ lt
  · exact symm (sep _ _ _ _ gt)

inductive Port where | image | row | offsets

def grant (h : Storage) (caps : List Nat) (i : Fin caps.length) : Port → Loan
  | .image => ⟨h.image, .read⟩
  | .row => ⟨⟨h.jobs, i.val * h.rowBytes, h.rowBytes⟩, .write⟩
  | .offsets => ⟨offsets caps h.slots i, .write⟩

/-- Any two operations of distinct workers are race-free over these grants.
    Input bytes can be shared. The worker calculation and prefix scan determine
    separation within both writable allocations. -/
theorem lanes_compatible (h : Storage) (heap : h.separate) (caps : List Nat)
    {workers a b : Nat} (ha : a < workers) (hb : b < workers) (different : a ≠ b)
    (i j : Fin caps.length) (left : strided.visits a workers caps.length i)
    (right : strided.visits b workers caps.length j) (x y : Port) :
    (grant h caps i x).compatible (grant h caps j y) := by
  have ne : i ≠ j := by
    rintro rfl
    exact different (((visits_iff ha).mp left).2.symm.trans ((visits_iff hb).mp right).2)
  have oi := (offsets_fit caps h.slots i).1
  have oj := (offsets_fit caps h.slots j).1
  have row_sep : (grant h caps i .row).span.disjoint (grant h caps j .row).span := by
    have vals : i.val ≠ j.val := fun h => ne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne vals with before | after
    · refine Or.inr (Or.inr (Or.inr (.inl ?_)))
      simpa [grant, Nat.add_mul] using Nat.mul_le_mul_right h.rowBytes (show i.val + 1 ≤ j.val from before)
    · refine Or.inr (Or.inr (Or.inr (.inr ?_)))
      simpa [grant, Nat.add_mul] using Nat.mul_le_mul_right h.rowBytes (show j.val + 1 ≤ i.val from after)
  cases x <;> cases y
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl (Or.inl heap.1)
  · exact Or.inl (Or.inl (oj ▸ heap.2.1))
  · exact Or.inl (Or.inl heap.1.symm)
  · exact Or.inl row_sep
  · exact Or.inl (Or.inl (oj ▸ heap.2.2))
  · exact Or.inl (Or.inl (oi ▸ heap.2.1.symm))
  · exact Or.inl (Or.inl (oi ▸ heap.2.2.symm))
  · exact Or.inl (offset_sep caps h.slots ne)

theorem lanes_noRace (h : Storage) (heap : h.separate) (caps : List Nat)
    {workers a b : Nat} (ha : a < workers) (hb : b < workers) (different : a ≠ b)
    (i j : Fin caps.length) (left : strided.visits a workers caps.length i)
    (right : strided.visits b workers caps.length j) (x y : Port)
    (hx : (grant h caps i x).covers e) (hy : (grant h caps j y).covers f) : ¬ e.races f :=
  compatible_noRace (lanes_compatible h heap caps ha hb different i j left right x y) hx hy

def issued (h : Storage) (caps : List Nat) (i : Fin caps.length) : List Loan :=
  [.image, .row, .offsets].map (grant h caps i)

/-- Instantiate the worker guarantee with the actual foreign-indexer byte events.
    Pipeline.job_safe supplies ByteSafe on these grants for each accepted call. -/
theorem call_bytes_noRace (h : Storage) (heap : h.separate) (caps : List Nat)
    {workers a b : Nat} (ha : a < workers) (hb : b < workers) (different : a ≠ b)
    (i j : Fin caps.length) (left : strided.visits a workers caps.length i)
    (right : strided.visits b workers caps.length j)
    {first second : IndexGrants.Args}
    (safeX : IndexGrants.ByteSafe sizes (issued h caps i) first p xi v)
    (safeY : IndexGrants.ByteSafe sizes (issued h caps j) second q yi v')
    (ex : first.eventAt p xi v = some e) (ey : second.eventAt q yi v' = some f) : ¬ e.races f := by
  obtain ⟨_, g, hx, member, covers, _⟩ := safeX
  obtain ⟨_, g', hy, member', covers', _⟩ := safeY
  obtain rfl := Option.some.inj (hx.symm.trans ex)
  obtain rfl := Option.some.inj (hy.symm.trans ey)
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp member
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp member'
  exact lanes_noRace h heap caps ha hb different i j left right x y covers covers'

/-- While children run, the thread library may write handles into the worker
    table. Each child's read-only context occupies the prefix before the
    handle in its own row. This also covers creation of that very child. -/
theorem context_apart_from_handle (alloc context handle i j : Nat) :
    let width := context + handle
    (Span.mk alloc (i * width) context).disjoint ⟨alloc, j * width + context, handle⟩ := by
  dsimp only
  by_cases before : i ≤ j
  · refine Or.inr (Or.inr (Or.inr (.inl ?_)))
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ before) context
  · refine Or.inr (Or.inr (Or.inr (.inr ?_)))
    simpa [Nat.add_mul, Nat.add_assoc] using
      Nat.mul_le_mul_right (context + handle) (show j + 1 ≤ i by omega)

end Colang.HostPartition
