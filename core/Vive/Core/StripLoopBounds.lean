import Vive.Core.StripLoop
import Vive.Core.Reference.Operations

namespace Vive.Core.StripLoop
open Reference

private theorem mem_dedup {v : Nat} (xs seen : List Nat) :
    v ∈ List.eraseDups.loop xs seen ↔ v ∈ xs ∨ v ∈ seen := by
  induction xs generalizing seen with
  | nil => simp [List.eraseDups.loop]
  | cons x xs ih =>
    simp only [List.eraseDups.loop]
    cases found : seen.elem x with
    | false =>
      simp only [ih,List.mem_cons]
      constructor
      · rintro (tail|same|old)
        exact Or.inl (Or.inr tail)
        exact Or.inl (Or.inl same)
        exact Or.inr old
      · rintro ((same|tail)|old)
        exact Or.inr (Or.inl same)
        exact Or.inl tail
        exact Or.inr (Or.inr old)
    | true =>
      have member : x ∈ seen := by simpa using found
      simp only [ih,List.mem_cons]
      constructor
      · rintro (tail|old)
        exact Or.inl (Or.inr tail)
        exact Or.inr old
      · rintro ((rfl|tail)|old)
        exact Or.inr member
        exact Or.inl tail
        exact Or.inr old

theorem Loop.readAt (loop : Loop p) (read : Statement.read dst view layout ∈ loop.body) :
    view ∈ loop.views ∧ layout.bytes = loop.stride.toNat ∧
    ∃ (pc next no : Nat), p.code[pc]? = some (IR.Instruction.step (Op.byteLoad dst view (.reg loop.counter) layout) next no) := by
  obtain ⟨pc,_,next,atPC⟩ := loop.steps.member read
  obtain ⟨no,edge⟩ := atPC.edge
  refine ⟨?_,atPC.readFits.2,pc,next,no,edge⟩
  rw [loop.guardedViews,List.eraseDups,mem_dedup]
  exact Or.inl (List.mem_filterMap.mpr ⟨_,read,rfl⟩)

private def operations (p : CheckedProc) (pcs : List Nat) := pcs.mapM fun pc =>
  match p.code[pc]? with
  | some (.step op _ _) => some op
  | _ => none

theorem Steps.source_order (steps : Steps p counter limit stride first stop pcs body) :
    operations p pcs = some (body.map (Statement.source counter)) := by
  induction steps with
  | done => rfl
  | jump _ _ ih => exact ih
  | cons step _ ih =>
    obtain ⟨no,atPC⟩ := step.edge
    unfold operations at ih ⊢
    simp [List.mapM_cons,atPC,ih]

theorem Loop.header_test (loop : Loop p) (index : readArg s (.reg loop.counter) = .ok current)
    (bound : readArg s (.reg loop.limit) = .ok last) :
    runOp policy s mem (.cmp .le (.reg loop.counter) (.reg loop.limit)) =
      .ok ⟨decide (current ≤ last),s,mem⟩ := by
  simp [runOp,index,bound,IR.Cmp.eval,bind,pure,Except.bind,Except.pure]

theorem Loop.advance_word (loop : Loop p) (index : readArg s (.reg loop.counter) = .ok current) :
    runOp policy s mem (.bin .add loop.counter (.reg loop.counter) (.lit loop.stride)) =
      .ok ⟨true,s.set! loop.counter (some (.word (current+loop.stride))),mem⟩ := by
  have literal : readArg s (.lit loop.stride) = .ok loop.stride := rfl
  simp only [runOp,index,literal,IR.Bin.eval,bind,pure,Except.bind,Except.pure]

/-- Number of visits to the source loop's inclusive upper bound on the fast edge. -/
def trips (first last stride : Nat) := (last-first)/stride+1

theorem visiting (beginning : first ≤ last) (inside : j < trips first last stride) :
    first + j*stride ≤ last := by
  have le : j ≤ (last-first)/stride := by unfold trips at inside; omega
  have scaled := Nat.mul_le_mul_right stride le
  have floor := Nat.div_mul_le_self (last-first) stride
  omega

theorem finish (beginning : first ≤ last) (positive : 0 < stride) :
    last < first + trips first last stride*stride ∧
    first + trips first last stride*stride ≤ last+stride := by
  have total := Nat.div_add_mod (last-first) stride
  rw [Nat.mul_comm stride ((last-first)/stride)] at total
  have remainder := Nat.mod_lt (last-first) positive
  simp only [trips,Nat.add_mul,Nat.one_mul]
  omega

theorem fits_word (beginning : first ≤ last) (positive : 0 < stride) (room : last+stride < 2^64) :
    trips first last stride < 2^64 ∧ first + trips first last stride*stride < 2^64 := by
  have bounded := (finish beginning positive).2
  have floor := Nat.div_le_self (last-first) stride
  exact ⟨by unfold trips; omega, by omega⟩

/-- The unsigned expression used for both lanes and the exit index agrees with
    the natural-number recurrence whenever the final address fits. -/
theorem word_index (room : first+j*stride < 2^64) :
    (UInt64.ofNat first + UInt64.ofNat j * UInt64.ofNat stride).toNat = first+j*stride := by
  rw [← UInt64.ofNat_mul,← UInt64.ofNat_add,UInt64.toNat_ofNat',Nat.mod_eq_of_lt room]

/-- The inner eight visits retain source order. The remaining visits form one
    scalar tail, including when the original loop is shorter than a block. -/
def blocks : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, first, stride => List.range' first 8 stride ++ blocks n (first+stride*8) stride

private theorem blocks_eq (n first stride : Nat) : blocks n first stride = List.range' first (n*8) stride := by
  induction n generalizing first with
  | zero => simp [blocks]
  | succ n ih => rw [blocks,ih,List.range'_append]; congr 1; omega

def schedule (first stride n : Nat) :=
  blocks (n/8) first stride ++ List.range' (first+stride*(n/8*8)) (n%8) stride

theorem schedule_eq (first stride n : Nat) : schedule first stride n = List.range' first n stride := by
  rw [schedule,blocks_eq,List.range'_append]
  congr 1; omega

/-- The equality applies to an arbitrary state transition, including register
    values left by the last iteration and failure outcomes. -/
theorem fold_eq (one : α → Nat → α) (s : α) (first stride n : Nat) :
    (schedule first stride n).foldl one s = (List.range' first n stride).foldl one s := by rw [schedule_eq]

/-- Every load in an admitted fast iteration has the same actual slots and
    memory as the Core reference step, with its original address and byte order. -/
theorem guarded_load (beginning : first ≤ last) (inside : j < trips first last stride)
    (width : layout.bytes ≤ view.length) (guarded : last ≤ view.length-layout.bytes)
    (address : atWord.toNat = first+j*stride)
    (loadView : readByteView s src = .ok view) (loadIndex : readArg s (.reg index) = .ok atWord) :
    runOp policy s mem (.byteLoad dst src (.reg index) layout) =
      .ok ⟨true,s.set! dst (some (.word (view.wordAt mem atWord.toNat layout))),mem⟩ := by
  have within := visiting beginning inside
  have safe : ¬ atWord.toNat + layout.bytes > view.length := by omega
  simp [runOp,loadView,loadIndex,safe,bind,pure,Except.bind,Except.pure]

theorem Loop.selected_load (loop : Loop p) {first last j : Nat} (hit : Statement.read dst src layout ∈ loop.body)
    (beginning : first ≤ last) (inside : j < trips first last loop.stride.toNat)
    (guards : ∀ v ∈ loop.views, ∀ desc, readByteView s v = .ok desc →
      loop.stride.toNat ≤ desc.length ∧ last ≤ desc.length-loop.stride.toNat)
    (address : atWord.toNat = first+j*loop.stride.toNat)
    (descriptor : readByteView s src = .ok view) (index : readArg s (.reg loop.counter) = .ok atWord) :
    ∃ (pc next no : Nat), p.code[pc]? = some (IR.Instruction.step (Op.byteLoad dst src (.reg loop.counter) layout) next no) ∧
      runOp policy s mem (.byteLoad dst src (.reg loop.counter) layout) =
        .ok ⟨true,s.set! dst (some (.word (view.wordAt mem atWord.toNat layout))),mem⟩ := by
  obtain ⟨member,width,pc,next,no,edge⟩ := loop.readAt hit
  obtain ⟨enough,lastFits⟩ := guards src member view descriptor
  exact ⟨pc,next,no,edge,guarded_load beginning inside (width ▸ enough) (width ▸ lastFits) address descriptor index⟩

/-- Every admitted instruction preserves memory and every slot other than its
    destination, including a refused read that leaves all slots untouched. -/
theorem Statement.frame (stmt : Statement) (executed : runOp policy s mem (stmt.source counter) = .ok out) :
    out.mem = mem ∧ ∀ i, i ≠ stmt.dst → out.slots[i]? = s[i]? := by
  cases stmt with
  | set dst a =>
    cases read : readArg s a <;> simp [Statement.source,runOp,read,bind,pure,Except.bind,Except.pure] at executed
    cases executed
    exact ⟨rfl,fun i h => by change i ≠ dst at h; exact Array.getElem?_setIfInBounds_ne h.symm⟩
  | bin fn dst a b =>
    cases aVal : readArg s a <;> cases bVal : readArg s b <;>
      simp [Statement.source,runOp,aVal,bVal,bind,pure,Except.bind,Except.pure] at executed
    cases executed
    exact ⟨rfl,fun i h => by change i ≠ dst at h; exact Array.getElem?_setIfInBounds_ne h.symm⟩
  | read dst src layout =>
    cases descriptor : readByteView s src <;> cases index : readArg s (.reg counter) <;>
      simp [Statement.source,runOp,descriptor,index,bind,pure,Except.bind,Except.pure] at executed
    split at executed
    · cases executed; exact ⟨rfl,fun _ _ => rfl⟩
    · cases executed
      exact ⟨rfl,fun i h => by change i ≠ dst at h; exact Array.getElem?_setIfInBounds_ne h.symm⟩

end Vive.Core.StripLoop
