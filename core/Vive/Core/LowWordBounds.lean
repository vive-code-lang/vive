import Vive.Core.LowWordPlan
import Vive.Core.Reference.Primitive.Eval
import Vive.Core.ReferenceFacts

namespace Vive.Core.LowWord
open Reference

theorem selected_word {p : CheckedProc} (hit : i ∈ select p) : LocalWord p i := by
  unfold select at hit
  split at hit
  · exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hit).2).1).1
  · contradiction

theorem selected_local {p : CheckedProc} (hit : i ∈ select p) : p.decl.args.length ≤ i :=
  (selected_word hit).1

theorem selected_at {p : CheckedProc} {pc yes no : Nat} (hit : i ∈ select p)
    (atPC : p.code[pc]? = some (.step op yes no)) :
    permits i op = true := by
  unfold select at hit
  split at hit
  · obtain ⟨bound,same⟩ := Array.getElem?_eq_some_iff.mp atPC
    have all := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hit).2).2
    simpa [same,accepts] using Array.all_eq_true.mp all pc bound
  · contradiction

variable {x y u v mask : UInt64} {narrow : Bool} {f : Bin} {width : WordWidth}

def agrees (narrow : Bool) (x y : UInt64) : Prop :=
  if narrow then x.toUInt32 = y.toUInt32 else x = y

theorem agrees_low (same : agrees narrow x y) : x.toUInt32 = y.toUInt32 := by
  cases narrow <;> simp [agrees] at same
  · rw [same]
  · exact same

theorem modular_congr (op : modular f = true) (a : x.toUInt32 = u.toUInt32)
    (b : y.toUInt32 = v.toUInt32) : (f.eval x y).toUInt32 = (f.eval u v).toUInt32 := by
  cases f <;> simp_all [modular,IR.Bin.eval]

theorem mod_congr (h : x.toUInt32 = y.toUInt32) {n : Nat} (dvd : n ∣ 2^32) :
    x.toNat % n = y.toNat % n := by
  have eq := congrArg UInt32.toNat h
  simp only [UInt64.toNat_toUInt32] at eq
  simpa only [Nat.mod_mod_of_dvd _ dvd] using congrArg (· % n) eq

theorem shift_congr (small : signedLow (.ashr width) = true)
    (a : x.toUInt32 = u.toUInt32) (b : y.toUInt32 = v.toUInt32) :
    width.signedShift x y = width.signedShift u v := by
  have divisors : 2^width.bits ∣ 2^32 ∧ width.bits ∣ 2^32 := by
    cases width <;> simp [signedLow,IR.WordWidth.bits] at * <;> decide
  have value := mod_congr a divisors.1
  have count := mod_congr b divisors.2
  simp only [IR.WordWidth.signedShift,Id.run, value, count]

theorem mask_congr (h : x.toUInt32 = y.toUInt32) (small : mask.toNat < 2^32) :
    x &&& mask = y &&& mask := by
  calc
    x &&& mask = (x &&& mask).toUInt32.toUInt64 := by
      apply UInt64.toNat_inj.mp
      have bound : (x &&& mask).toNat < 2^32 := by
        rw [UInt64.toNat_and]
        exact Nat.lt_of_le_of_lt Nat.and_le_right small
      simp only [UInt32.toNat_toUInt64,UInt64.toNat_toUInt32,Nat.mod_eq_of_lt bound]
    _ = (y &&& mask).toUInt32.toUInt64 := by simp [h]
    _ = y &&& mask := by
      apply UInt64.toNat_inj.mp
      have bound : (y &&& mask).toNat < 2^32 := by
        rw [UInt64.toNat_and]
        exact Nat.lt_of_le_of_lt Nat.and_le_right small
      simp only [UInt32.toNat_toUInt64,UInt64.toNat_toUInt32,Nat.mod_eq_of_lt bound]

private def Operand (i : Nat) : Arg → UInt64 → UInt64 → Prop
  | .lit w, a, b => a = w ∧ b = w
  | .reg j, a, b => agrees (i == j) a b

private theorem operand_exact (h : Operand i a x u) (away : names i a = false) : x = u := by
  cases a with
  | lit w => exact h.1.trans h.2.symm
  | reg j => simpa [Operand,agrees,names,show (i == j) = false from away] using h

private theorem operand_low (h : Operand i a x u) : x.toUInt32 = u.toUInt32 := by
  cases a with
  | lit w => rw [h.1,h.2]
  | reg j => exact agrees_low h

private theorem operand_mask (h : Operand i a x u) (small : smallMask a = true) :
    x = u ∧ x.toNat < 2^32 := by
  cases a with
  | lit w => exact ⟨h.1.trans h.2.symm,h.1 ▸ of_decide_eq_true small⟩
  | reg _ => contradiction

private theorem exact_agrees (same : x = u) : agrees narrow x u := by
  cases narrow <;> simp [agrees,same]

private theorem bin_agrees (ok : permits i (.bin f d a b) = true)
    (left : Operand i a x u) (right : Operand i b y v) :
    agrees (d == i) (f.eval x y) (f.eval u v) := by
  by_cases observed : names i a || names i b
  · by_cases small : signedLow f
    · cases f <;> simp [signedLow] at small
      exact exact_agrees (shift_congr small (operand_low left) (operand_low right))
    · by_cases reduced : (d == i && modular f) = true
      · obtain ⟨same,modulo⟩ := Bool.and_eq_true_iff.mp reduced
        simpa [agrees,same] using modular_congr modulo (operand_low left) (operand_low right)
      · have maskHit : masked f a b = true := by
          simpa [permits,observed,small,reduced] using ok
        cases f <;> simp [masked] at maskHit
        rcases maskHit with l | r
        · obtain ⟨same,bound⟩ := operand_mask left l
          apply exact_agrees
          change x &&& y = u &&& v
          rw [same,UInt64.and_comm u y,UInt64.and_comm u v]
          exact mask_congr (operand_low right) (same ▸ bound)
        · obtain ⟨same,bound⟩ := operand_mask right r
          apply exact_agrees
          simpa [IR.Bin.eval,same] using mask_congr (operand_low left) (same ▸ bound)
  · have ⟨l,r⟩ : names i a = false ∧ names i b = false := by simpa using observed
    exact exact_agrees (by rw [operand_exact left l,operand_exact right r])

/-- Two executions differ only in the upper bits of this local word. Vacancy,
    other value types and the entire frame outside that local agree exactly. -/
inductive Cell (i j : Nat) : Option (Option Value) → Option (Option Value) → Prop
  | same (v) : Cell i j v v
  | word {a b : UInt64} (atSlot : j = i) (low : a.toUInt32 = b.toUInt32) :
      Cell i j (some (some (.word a))) (some (some (.word b)))

private theorem Cell.cases_words (h : Cell i j a b) :
    a = b ∨ ∃ x y : UInt64, j = i ∧ x.toUInt32 = y.toUInt32 ∧
      a = some (some (.word x)) ∧ b = some (some (.word y)) := by
  cases h with
  | same => exact .inl rfl
  | word atSlot low => exact .inr ⟨_,_,atSlot,low,rfl,rfl⟩

structure Frame (i : Nat) (s t : Slots) : Prop where
  size : s.size = t.size
  cell : ∀ j, Cell i j s[j]? t[j]?

/-- Native uint32_t assignment discards exactly these bits. -/
def truncate (i : Nat) (slots : Slots) : Slots :=
  match slots[i]? with
  | some (some (.word w)) => slots.set! i (some (.word w.toUInt32.toUInt64))
  | _ => slots

theorem Frame.truncate_right (h : Frame i s t) : Frame i s (truncate i t) := by
  unfold truncate
  split
  next w found =>
    refine ⟨by simpa [Array.set!_eq_setIfInBounds] using h.size,fun j => ?_⟩
    by_cases eq : j = i
    · subst j
      have bound := (Array.getElem?_eq_some_iff.mp found).1
      simp only [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt bound]
      rcases (h.cell i).cases_words with same | ⟨lhs,rhs,_,low,left,right⟩
      · rw [same,found]; exact .word rfl (by simp only [UInt32.toUInt32_toUInt64])
      · rw [left]
        have : rhs = w := by simpa using right.symm.trans found
        exact .word rfl (by simpa only [UInt32.toUInt32_toUInt64,this] using low)
    · simpa [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne (Ne.symm eq)] using h.cell j
  next => exact h

theorem Frame.other (h : Frame i s t) (away : j ≠ i) : s[j]? = t[j]? := by
  rcases (h.cell j).cases_words with eq | ⟨_,_,same,_⟩
  · exact eq
  · exact False.elim (away same)

private theorem word_cell (ok : agrees (d == i) x u) :
    Cell i d (some (some (.word x))) (some (some (.word u))) := by
  by_cases same : d = i
  · exact .word same (by simpa [agrees,same] using ok)
  · have eq : x = u := by simpa [agrees,same] using ok
    subst u; exact .same _

private theorem Frame.write (h : Frame i s t) (ok : agrees (d == i) x u) :
    Frame i (s.set! d (some (.word x))) (t.set! d (some (.word u))) := by
  refine ⟨by simpa [Array.set!_eq_setIfInBounds] using h.size,fun j => ?_⟩
  by_cases same : j = d
  · subst j
    by_cases bound : d < s.size
    · have bound' : d < t.size := h.size ▸ bound
      simpa [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt bound,
        Array.getElem?_setIfInBounds_self_of_lt bound'] using word_cell ok
    · have bound' : ¬d < t.size := h.size ▸ bound
      simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self,bound,bound',Cell.same]
  · simpa [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne (Ne.symm same)] using h.cell j

private theorem Frame.read (h : Frame i s t) (read : readArg s a = .ok x) :
    ∃ u, readArg t a = .ok u ∧ Operand i a x u := by
  cases a with
  | lit w =>
    have : x = w := by simpa [readArg,pure,Except.pure] using read.symm
    subst x; exact ⟨w,rfl,rfl,rfl⟩
  | reg j =>
    rcases (h.cell j).cases_words with eq | ⟨lhs,rhs,loc,low,before,after⟩
    · exact ⟨x,(readArg_reg_congr eq.symm).trans read,exact_agrees rfl⟩
    · cases (readArg_reg_iff.mpr before).symm.trans read
      exact ⟨rhs,readArg_reg_iff.mpr after,by simpa [Operand,agrees,loc] using low⟩

/-- Every actual instruction in a selected procedure takes the same edge and
    preserves the entire memory when this local holds a low-word representative. -/
theorem reference_step {p : CheckedProc} {pc yes no : Nat} (hit : i ∈ select p)
    (atPC : p.code[pc]? = some (.step op yes no)) (frame : Frame i s t)
    (run : runOp policy s mem op = .ok out) :
    ∃ alt, runOp policy t mem op = .ok alt ∧ alt.ok = out.ok ∧ alt.mem = out.mem ∧
      Frame i out.slots alt.slots := by
  have permit := selected_at hit atPC
  cases op <;> try exact False.elim (Bool.false_ne_true permit)
  case set d a =>
    obtain ⟨x,read,done⟩ := Result.bind_ok run; cases done
    obtain ⟨u,seen,operand⟩ := frame.read read
    have pair : agrees (d == i) x u := by
      by_cases used : names i a
      · have same : (d == i) = true := by simpa [permits,used] using permit
        simpa [agrees,same] using operand_low operand
      · exact exact_agrees (operand_exact operand (by simpa using used))
    exact ⟨⟨true,t.set! d (some (.word u)),mem⟩,by simp [runOp,seen,bind,pure,Except.bind,Except.pure],
      rfl,rfl,frame.write pair⟩
  case bin f d a b =>
    obtain ⟨x,left,more⟩ := Result.bind_ok run; obtain ⟨y,right,done⟩ := Result.bind_ok more; cases done
    obtain ⟨u,lu,first⟩ := frame.read left; obtain ⟨v,rv,second⟩ := frame.read right
    exact ⟨⟨true,t.set! d (some (.word (f.eval u v))),mem⟩,by simp [runOp,lu,rv,bind,pure,Except.bind,Except.pure],rfl,rfl,
      frame.write (bin_agrees permit first second)⟩
  case cmp f a b =>
    obtain ⟨x,left,more⟩ := Result.bind_ok run; obtain ⟨y,right,done⟩ := Result.bind_ok more; cases done
    obtain ⟨u,lu,first⟩ := frame.read left; obtain ⟨v,rv,second⟩ := frame.read right
    obtain ⟨ac,bc⟩ : names i a = false ∧ names i b = false := by simpa [permits] using permit
    cases operand_exact first ac; cases operand_exact second bc
    exact ⟨⟨f.eval x y,t,mem⟩,by simp [runOp,lu,rv,bind,pure,Except.bind,Except.pure],rfl,rfl,frame⟩
  case len d src =>
    obtain ⟨n,len,done⟩ := Result.bind_ok run; cases done
    have away : src ≠ i := Ne.symm (by simpa [permits] using permit)
    have same : readLength t src = readLength s src := by simp only [readLength,liveAt,frame.other away]
    exact ⟨⟨true,t.set! d (some (.word n.toUInt64)),mem⟩,by simp [runOp,same,len,bind,pure,Except.bind,Except.pure],
      rfl,rfl,frame.write (exact_agrees rfl)⟩
  case byteLoad d src index layout =>
    obtain ⟨view,read,more⟩ := Result.bind_ok run; obtain ⟨x,idx,done⟩ := Result.bind_ok more
    obtain ⟨away,ac⟩ : i ≠ src ∧ names i index = false := by simpa [permits] using permit
    have same : readByteView t src = readByteView s src := by simp only [readByteView,liveAt,frame.other (Ne.symm away)]
    obtain ⟨u,lu,first⟩ := frame.read idx; cases operand_exact first ac
    by_cases refused : x.toNat + layout.bytes > view.length
    · simp [refused,pure,Except.pure] at done; cases done
      exact ⟨⟨false,t,mem⟩,by simp [runOp,same,read,lu,refused,bind,pure,Except.bind,Except.pure],rfl,rfl,frame⟩
    · simp [refused,pure,Except.pure] at done; cases done
      exact ⟨⟨true,t.set! d (some (.word (view.wordAt mem x.toNat layout))),mem⟩,
        by simp [runOp,same,read,lu,refused,bind,pure,Except.bind,Except.pure],rfl,rfl,
        frame.write (exact_agrees rfl)⟩

/-- Repeated steps may store the local in exactly 32 bits after every write.
    The resulting branch, memory and every other slot still match the raw step. -/
theorem truncated_step {p : CheckedProc} {pc yes no : Nat} (hit : i ∈ select p)
    (atPC : p.code[pc]? = some (.step op yes no)) (frame : Frame i s t)
    (run : runOp policy s mem op = .ok out) :
    ∃ alt, runOp policy t mem op = .ok alt ∧ alt.ok = out.ok ∧ alt.mem = out.mem ∧
      Frame i out.slots (truncate i alt.slots) := by
  obtain ⟨alt,step,edge,memory,equivalent⟩ := reference_step hit atPC frame run
  exact ⟨alt,step,edge,memory,equivalent.truncate_right⟩

/-- Compose independent local representations while keeping every formal
    parameter, memory effect and control-flow edge observable. -/
inductive Locals (p : CheckedProc) (source : Slots) : Slots → Prop
  | same : Locals p source source
  | localStep (before : Locals p source mid) (chosen : i ∈ select p) (one : Frame i mid t) : Locals p source t

theorem Locals.formal (state : Locals p s t) (formal : j < p.decl.args.length) : s[j]? = t[j]? := by
  induction state with
  | same => rfl
  | localStep _ hit one ih =>
    have low := selected_local hit
    exact ih.trans (one.other (by omega))

private theorem Locals.run {p : CheckedProc} {pc yes no : Nat} (state : Locals p s t)
    (atPC : p.code[pc]? = some (.step op yes no))
    (run : runOp policy s mem op = .ok out) :
    ∃ alt, runOp policy t mem op = .ok alt ∧ alt.ok = out.ok ∧ alt.mem = out.mem ∧
      Locals p out.slots alt.slots := by
  induction state with
  | same => exact ⟨out,run,rfl,rfl,.same⟩
  | localStep _ hit one ih =>
    obtain ⟨mid,prev,edge,memory,rel⟩ := ih
    obtain ⟨alt,step,edge',mem',next⟩ := reference_step hit atPC one prev
    exact ⟨alt,step,edge'.trans edge,mem'.trans memory,.localStep rel hit next⟩

private theorem Locals.narrow_each {xs : List Nat} (state : Locals p s t) (sub : ∀ i ∈ xs, i ∈ select p) :
    Locals p s (xs.foldl (fun frame i => truncate i frame) t) := by
  induction xs generalizing t with
  | nil => exact state
  | cons i tail ih =>
    have equal : Frame i t t := ⟨rfl,fun _ => .same _⟩
    exact ih (.localStep state (sub i (by simp)) equal.truncate_right) (fun j mem => sub j (by simp [mem]))

/-- One checked instruction, followed by every selected C local assignment to
    32-bit storage, simulates the actual instruction on full-width Core words. -/
theorem selected_step {p : CheckedProc} {pc yes no : Nat} (state : Locals p s t)
    (atPC : p.code[pc]? = some (.step op yes no)) (run : runOp policy s mem op = .ok out) :
    ∃ alt, runOp policy t mem op = .ok alt ∧ alt.ok = out.ok ∧ alt.mem = out.mem ∧
      Locals p out.slots ((select p).foldl (fun frame i => truncate i frame) alt.slots) := by
  obtain ⟨alt,step,edge,memory,rel⟩ := state.run atPC run
  exact ⟨alt,step,edge,memory,rel.narrow_each (fun _ chosen => chosen)⟩

end Vive.Core.LowWord
