import Vive.Values.Reference.Machine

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

structure EntryMinimum (proc : CheckedProc) where
  source : Nat
  failure : Nat
  group : Group proc source failure 0
  nonempty : group.reads ≠ []
  refused : proc.code[failure]? = some (.ret false)
  spanInput : (proc.decl.args[source]?).any (fun arg => arg.live && arg.ty == .span) = true

def entryMinimum? (proc : CheckedProc) : Option (EntryMinimum proc) := do
  match (proc.code[0]? : Option Instr) with
  | some (.step (.load _ src (.lit _)) _ no) =>
    if span : (proc.decl.args[src]?).any (fun arg => arg.live && arg.ty == .span) = true then
      match ret : proc.code[no]? with
      | some (.ret false) =>
        let g ← atPC? proc src 0 no
        match present : g.reads with
        | [] => none
        | _ :: _ => return ⟨src,no,g,(by simp [present]),ret,span⟩
      | _ => none
    else none
  | _ => none

private def load (cells : Subarray UInt64) (s : Slots) (r : Read) : Slots :=
  s.set! r.dst (some (.word cells[r.index.toNat]!))

private theorem read_other (away : dst ≠ source) :
    readWords (s.set! dst v) source = readWords s source := by
  simp [readWords, liveAt, Array.set!_eq_setIfInBounds, away]

private theorem advance_load (hit : proc.code[pc]? = some (.step (.load dst src (.lit i)) yes no))
    (seen : readWords slots src = .ok cells) (inside : i.toNat < cells.size) :
    advance p policy ⟨proc,pc,slots⟩ stack mem =
      .ok (.next ⟨proc,yes,load cells slots ⟨dst,i⟩⟩ stack mem) := by
  have value : cells[i.toNat]? = some cells[i.toNat]! := by simp [getElem?_pos,getElem!_pos,inside]
  simp [advance,hit,runOp,seen,readArg,value,load,bind,Except.bind,pure,Except.pure]

private theorem advance_missing (hit : proc.code[pc]? = some (.step (.load dst src (.lit i)) yes no))
    (seen : readWords slots src = .ok cells) (outside : ¬ i.toNat < cells.size) :
    advance p policy ⟨proc,pc,slots⟩ stack mem = .ok (.next ⟨proc,no,slots⟩ stack mem) := by
  have miss : cells[i.toNat]? = none := by simp [getElem?_neg,outside]
  simp [advance,hit,runOp,seen,readArg,miss,bind,Except.bind,pure,Except.pure]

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
    have stepped := advance_load (p := p) (policy := policy) (mem := mem) (stack := stack) hit seen here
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
      have step : advance p policy ⟨proc,pc,slots⟩ stack mem =
          .ok (.next ⟨proc,yes,next⟩ stack mem) := by
        simpa [next,load,writeAt,hi] using
          (advance_load (p := p) (policy := policy) (stack := stack) (mem := mem) hit seen valid)
      have same : readWords next source = .ok cells := (read_other away).trans seen
      have keep : recovered cells next dst (first+1) = recovered cells slots dst first := by
        by_cases more : first+1 < cells.size
        · simp [recovered,more,inside,next,writeAt]
        · have last : cells.size-1 = first := by omega
          simp [recovered,more,inside,next,last]
      rw [show cells.size - first + 1 + fuel = (cells.size - (first+1) + 1 + fuel) + 1 by omega]
      simp only [exec,step,bind,Except.bind]
      rw [ih tail has same (by omega), keep]
    · have step := advance_missing (p := p) (policy := policy) (stack := stack)
        (mem := mem) hit seen (show ¬ idx.toNat < cells.size from hi ▸ inside)
      rw [show cells.size-first+1+fuel = fuel+1 by omega]
      simp [exec,step,recovered,inside,bind,Except.bind]

/-- A missing literal in a chained group reaches the shared failure edge after
    a bounded number of actual steps. Memory, stack and remaining fuel agree. -/
private theorem Chain.short_eq {failure : Nat} (chain : Chain proc source failure pc reads finish)
    (present : reads ≠ []) (seen : readWords slots source = .ok cells)
    (short : cells.size ≤ maximum reads) :
    ∃ steps t, 0 < steps ∧ steps ≤ reads.length ∧ ∀ fuel,
      exec p policy (steps+fuel) ⟨proc,pc,slots⟩ stack mem =
        exec p policy fuel ⟨proc,failure,t⟩ stack mem := by
  induction chain generalizing slots with
  | stop => contradiction
  | @read pc dst yes reads finish index hit away rest ih =>
    simp only [maximum] at short
    by_cases valid : index.toNat < cells.size
    · let next := load cells slots ⟨dst,index⟩
      have step := advance_load (p := p) (policy := policy) (stack := stack) (mem := mem) hit seen valid
      have kept : readWords next source = .ok cells := (read_other away).trans seen
      have later : cells.size ≤ maximum reads := by omega
      have more : reads ≠ [] := by rintro rfl; simp [maximum] at later; omega
      obtain ⟨n,t,hn,le,run⟩ := ih more kept later
      refine ⟨n+1,t,by omega,by simp; omega,?_⟩
      intro fuel
      rw [show n+1+fuel = (n+fuel)+1 by omega]
      simpa only [exec,step,bind,Except.bind] using run fuel
    · have step := advance_missing (p := p) (policy := policy) (stack := stack) (mem := mem) hit seen valid
      refine ⟨1,slots,by decide,by simp,?_⟩
      intro fuel
      rw [Nat.add_comm 1 fuel]
      simp only [exec,step,bind,Except.bind]

/-- A short host span can return failure before validation of the other host
    arguments. The original root call returns false with the same memory. -/
theorem EntryMinimum.refuses (entry : EntryMinimum proc)
    (seen : readWords slots entry.source = .ok cells) (short : cells.size ≤ maximum entry.group.reads) :
    ∃ steps t, steps ≤ entry.group.reads.length+1 ∧ ∀ fuel,
      exec p policy (steps+fuel) ⟨proc,0,slots⟩ [] mem = .ok (.returned false t,mem) := by
  obtain ⟨n,t,_,bound,run⟩ := entry.group.checked.short_eq (p := p) (policy := policy)
    (stack := []) (mem := mem) entry.nonempty seen short
  refine ⟨n+1,t,by omega,?_⟩
  intro fuel
  rw [show n+1+fuel = n+(fuel+1) by omega, run]
  simp [exec,advance,entry.refused,bind,Except.bind,pure,Except.pure]

end Vive.Values.LoadRuns
