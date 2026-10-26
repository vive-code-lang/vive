import Vive.Values.Run

/-! One length test can cover a sequence of literal-index word loads. The normal
    instructions remain available to a short input or a jump into the middle. -/
namespace Vive.Values.LoadRuns
open Reference Reference.Machine

structure Read where
  dst : Nat
  index : UInt64
  deriving Inhabited

/-- Every successful edge in a group is an instruction in the original procedure.
    No read overwrites the descriptor that supplied the common bound. -/
inductive Chain (proc : CheckedProc) (source failure : Nat) : Nat → List Read → Nat → Prop where
  | stop : Chain proc source failure pc [] pc
  | read (hit : proc.code[pc]? = some (.step (.load dst source (.lit index)) yes failure))
      (away : dst ≠ source) (rest : Chain proc source failure yes reads finish) :
      Chain proc source failure pc (⟨dst, index⟩ :: reads) finish

structure Group (proc : CheckedProc) (source failure start : Nat) where
  reads : List Read
  finish : Nat
  checked : Chain proc source failure start reads finish

private def collect (proc : CheckedProc) (source pc failure : Nat) : Nat → Group proc source failure pc
  | 0 => ⟨[], pc, .stop⟩
  | fuel + 1 => Id.run do
    match hit : proc.code[pc]? with
    | some (.step (.load dst s (.lit idx)) yes no) =>
      if h : s = source ∧ dst ≠ source ∧ yes = pc + 1 ∧ no = failure then
        let rest := collect proc source yes failure fuel
        return ⟨⟨dst,idx⟩ :: rest.reads, rest.finish,
          .read (h.2.2.2 ▸ h.1 ▸ hit) h.2.1 rest.checked⟩
      return ⟨[],pc,.stop⟩
    | _ => return ⟨[],pc,.stop⟩

def maximum : List Read → Nat
  | [] => 0
  | r :: rest => max r.index.toNat (maximum rest)

/-- Each read replaces the same word with the next element of the view. -/
def consecutive (dst first : Nat) : List Read → Bool
  | [] => true
  | r :: rs => r.dst == dst && r.index.toNat == first && consecutive dst (first+1) rs

/-- Emit at most sixteen copied assignments. Consecutive overwrites collapse to
    one assignment, so up to sixty-four may share a single comparison. Distinct
    recovery edges keep their ordinary checks. -/
def atPC? (proc : CheckedProc) (source pc failure : Nat) : Option (Group proc source failure pc) := do
  let group := collect proc source pc failure 16
  guard (group.reads.length ≥ 3)
  if group.reads.length == 16 then
    if let head :: _ := group.reads then
      if consecutive head.dst head.index.toNat group.reads then
        let longer := collect proc source pc failure 64
        if consecutive head.dst head.index.toNat longer.reads then return longer
  return group

private def load (cells : Subarray UInt64) (s : Slots) (r : Read) : Slots :=
  s.set! r.dst (some (.word cells[r.index.toNat]!))

private theorem read_other (away : dst ≠ source) :
    readWords (s.set! dst v) source = readWords s source := by
  simp [readWords, liveAt, Array.set!_eq_setIfInBounds, away]

/-- The guarded reads reproduce the exact original interpreter execution, with
    unchanged memory, continuations and remaining fuel at the common successor. -/
theorem Chain.exec_eq {failure : Nat} (chain : Chain proc source failure pc reads finish)
    (seen : readWords slots source = .ok cells) (room : maximum reads < cells.size) :
    exec p policy (reads.length + fuel) ⟨proc,pc,slots⟩ stack mem =
      exec p policy fuel ⟨proc,finish,reads.foldl (load cells) slots⟩ stack mem := by
  induction chain generalizing slots with
  | stop => simp
  | @read pc dst yes reads finish index hit away rest ih =>
    have here : index.toNat < cells.size := Nat.lt_of_le_of_lt (Nat.le_max_left ..) room
    have later : maximum reads < cells.size := Nat.lt_of_le_of_lt (Nat.le_max_right ..) room
    let r : Read := ⟨dst,index⟩
    have found : cells[index.toNat]? = some cells[index.toNat]! := by
      simp [getElem?_pos, getElem!_pos, here]
    have raw : runOp policy slots mem (.load dst source (.lit index)) =
        .ok ⟨true,load cells slots r,mem⟩ := by
      simp [runOp,seen,readArg,found,load,r,bind,Except.bind,pure,Except.pure]
    have stepped : advance p policy ⟨proc,pc,slots⟩ stack mem =
        .ok (.next ⟨proc,yes,load cells slots r⟩ stack mem) := by
      simp [advance,hit,raw,bind,Except.bind,pure,Except.pure]
    have kept : readWords (load cells slots r) source = .ok cells :=
      (read_other away).trans seen
    simp only [List.length_cons, Nat.succ_add, exec, stepped, bind, Except.bind, List.foldl_cons]
    exact ih kept later


def writeAt (cells : Subarray UInt64) (slots : Slots) (dst i : Nat) : Slots :=
  slots.set! dst (some (.word cells[i]!))

private theorem consecutive_result (ok : consecutive dst first reads = true)
    (present : reads ≠ []) :
    maximum reads = first + reads.length - 1 ∧
    reads.foldl (load cells) slots = writeAt cells slots dst (first + reads.length - 1) := by
  induction reads generalizing first slots with
  | nil => contradiction
  | cons r rs ih =>
    simp only [consecutive, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨hd,hi⟩,tail⟩ := ok
    cases rs with
    | nil => simp [maximum, load, writeAt, hd, hi]
    | cons q qs =>
      have h := ih (slots := load cells slots r) tail (List.cons_ne_nil _ _)
      simp only [List.length_cons, List.foldl_cons] at h ⊢
      have pos : first + 1 + (qs.length + 1) - 1 = first + (qs.length + 1 + 1) - 1 := by omega
      constructor
      · simp only [maximum,hi]
        change max first (maximum (q :: qs)) = _
        rw [h.1, pos, Nat.max_eq_right (by omega)]
      · rw [h.2, pos]
        simp [load, writeAt, hd, hi]

/-- A complete run of consecutive overwrites exposes just its last read. -/
theorem Chain.overwrite_eq {failure : Nat} (chain : Chain proc source failure pc reads finish)
    (ok : consecutive dst first reads = true) (present : reads ≠ [])
    (seen : readWords slots source = .ok cells) (room : first + reads.length - 1 < cells.size) :
    exec p policy (reads.length + fuel) ⟨proc,pc,slots⟩ stack mem =
      exec p policy fuel ⟨proc,finish,writeAt cells slots dst (first + reads.length - 1)⟩ stack mem := by
  obtain ⟨bound,last⟩ := consecutive_result (cells := cells) (slots := slots) ok present
  rw [chain.exec_eq seen (bound.symm ▸ room), last]

def recovered (cells : Subarray UInt64) (slots : Slots) (dst first : Nat) : Slots :=
  if first < cells.size then writeAt cells slots dst (cells.size-1) else slots

/-- On a short run the first missing read takes the shared recovery edge. Before
    that edge, the destination holds the last readable word or its original value. -/
theorem Chain.overwrite_short_eq {failure : Nat} (chain : Chain proc source failure pc reads finish)
    (ok : consecutive dst first reads = true) (present : reads ≠ [])
    (seen : readWords slots source = .ok cells) (short : cells.size < first + reads.length) :
    exec p policy (cells.size-first+1+fuel) ⟨proc,pc,slots⟩ stack mem =
      exec p policy fuel ⟨proc,failure,recovered cells slots dst first⟩ stack mem := by
  induction chain generalizing slots first with
  | stop => contradiction
  | @read pc d yes reads finish idx hit away rest ih =>
    simp only [consecutive, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨hd,hi⟩,tail⟩ := ok
    subst d
    simp only [List.length_cons] at short
    by_cases inside : first < cells.size
    · have has : reads ≠ [] := by rintro rfl; simp at short; omega
      have valid : idx.toNat < cells.size := hi ▸ inside
      let next := writeAt cells slots dst first
      have value : cells[idx.toNat]? = some cells[first]! := by
        simp [hi,getElem?_pos,getElem!_pos,inside]
      have raw : runOp policy slots mem (.load dst source (.lit idx)) =
          .ok ⟨true,next,mem⟩ := by
        simp [runOp,seen,readArg,value,next,writeAt,bind,Except.bind,pure,Except.pure]
      have step : advance p policy ⟨proc,pc,slots⟩ stack mem =
          .ok (.next ⟨proc,yes,next⟩ stack mem) := by
        simp [advance,hit,raw,bind,Except.bind,pure,Except.pure]
      have same : readWords next source = .ok cells := (read_other away).trans seen
      have keep : recovered cells next dst (first+1) = recovered cells slots dst first := by
        by_cases more : first+1 < cells.size
        · simp [recovered,more,inside,next,writeAt]
        · have last : cells.size-1 = first := by omega
          simp [recovered,more,inside,next,last]
      rw [show cells.size - first + 1 + fuel = (cells.size - (first+1) + 1 + fuel) + 1 by omega]
      simp only [exec,step,bind,Except.bind]
      rw [ih tail has same (by omega), keep]
    · have miss : cells[idx.toNat]? = none := by simp [hi,getElem?_neg,inside]
      have raw : runOp policy slots mem (.load dst source (.lit idx)) =
          .ok ⟨false,slots,mem⟩ := by
        simp [runOp,seen,readArg,miss,bind,Except.bind,pure,Except.pure]
      have step : advance p policy ⟨proc,pc,slots⟩ stack mem =
          .ok (.next ⟨proc,failure,slots⟩ stack mem) := by
        simp [advance,hit,raw,bind,Except.bind,pure,Except.pure]
      rw [show cells.size-first+1+fuel = fuel+1 by omega]
      simp [exec,step,recovered,inside,bind,Except.bind]

end Vive.Values.LoadRuns
