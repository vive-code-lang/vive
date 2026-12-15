-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Execution
import Vive.Core.Reference.Library.Search.Model

/-! A certificate for the binary search loop in std/search.vive. The
    current interval [pos, pos+size] contains the requested insertion point.
    Each probe keeps that property and reduces the size to ⌈size/2⌉. -/
namespace Vive.Core.Reference.Library.Search
open Machine

structure Scratch where
  half : Nat
  mid : Nat
  value : Nat
  deriving DecidableEq

def Scratch.read (proc : CheckedProc) :=
  let dst (i : Nat) := match proc.code[i]? with
    | some (.step (.bin _ d ..) ..) | some (.step (.load d ..) ..) => d
    | _ => 0
  Scratch.mk (dst 4) (dst 5) (dst 6)

abbrev Scratch.permutation (l : Scratch) :=
  l=⟨6,7,8⟩ ∨ l=⟨6,8,7⟩ ∨ l=⟨7,6,8⟩ ∨ l=⟨7,8,6⟩ ∨ l=⟨8,6,7⟩ ∨ l=⟨8,7,6⟩

def Kernel.code (l : Scratch) : List Instr :=
  [.step (.set 3 (.lit 0)) 1 1,
   .step (.len 5 0) 2 2,
   .step (.cmp .eq (.reg 5) (.lit 0)) 15 3,
   .step (.cmp .lt (.lit 1) (.reg 5)) 4 11,
   .step (.bin .shr l.half (.reg 5) (.lit 1)) 5 5,
   .step (.bin .add l.mid (.reg 3) (.reg l.half)) 6 6,
   .step (.load l.value 0 (.reg l.mid)) 7 16,
   .step (.bin .order 4 (.reg l.value) (.reg 1)) 8 8,
   .step (.select .lt 3 (.reg 4) (.reg 2) (.reg l.mid) (.reg 3)) 9 9,
   .step (.bin .sub 5 (.reg 5) (.reg l.half)) 10 10,
   .jump 3,
   .step (.load l.value 0 (.reg 3)) 12 16,
   .step (.bin .order 4 (.reg l.value) (.reg 1)) 13 13,
   .step (.bin .add l.mid (.reg 3) (.lit 1)) 14 14,
   .step (.select .lt 3 (.reg 4) (.reg 2) (.reg l.mid) (.reg 3)) 15 15,
   .ret true, .fault]

structure Kernel (proc : CheckedProc) (l : Scratch := Scratch.read proc) : Prop where
  layout : l.permutation
  shape : proc.code.toList = Kernel.code l
  vacant : VacantLocals proc 5

def kernel? [DecidableEq Instr] (proc : CheckedProc) : Option (PLift (Kernel proc)) :=
  let l := Scratch.read proc
  if h : l.permutation ∧ proc.code.toList = Kernel.code l ∧ VacantLocals proc 5 then
    some ⟨⟨h.1,h.2.1,h.2.2⟩⟩ else none

theorem Kernel.site (k : Kernel proc l) (i : Nat) : proc.code[i]? = (Kernel.code l)[i]? := by
  rw [← Array.getElem?_toList,k.shape]

def Side.limit : Side → UInt64 | .lower => 1 | .upper => 2

private theorem limit_test (side : Side) (v key : UInt64) :
    IR.Cmp.lt.eval (IR.Bin.order.eval v key) side.limit = decide (side.before v key) := by
  by_cases lt : v < key
  · have ord := UInt64.lt_iff_toNat_lt.mp lt
    cases side <;> simp [IR.Cmp.eval,IR.Bin.eval,Side.before,Side.limit,lt,ord,Nat.le_of_lt ord]
  by_cases eq : v = key
  · subst v
    cases side <;> simp [IR.Cmp.eval,IR.Bin.eval,Side.before,Side.limit]
  · have ord : ¬v.toNat < key.toNat := fun h => lt (UInt64.lt_iff_toNat_lt.mpr h)
    have ne : v.toNat ≠ key.toNat := fun h => eq (UInt64.toNat_inj.mp h)
    have large : ¬v.toNat ≤ key.toNat := by omega
    cases side <;> simp [IR.Cmp.eval,IR.Bin.eval,Side.before,Side.limit,lt,eq,ord,large]

def fits (xs : Words) := xs.size < UInt64.size

private theorem small (fit : fits xs) (bounded : n ≤ xs.size) : n.toUInt64.toNat = n :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt bounded fit)

private structure Temp where
  order : Option Value := none
  half : Option Value := none
  mid : Option Value := none
  value : Option Value := none

private def slots (l : Scratch) (xs : Words) (key : UInt64) (side : Side) (pos size : UInt64) (t : Temp) : Slots :=
  let get i := if i = l.half then t.half else if i = l.mid then t.mid else t.value
  #[words xs,word key,word side.limit,word pos,t.order,word size,get 6,get 7,get 8]

def inputs (xs : Words) (key : UInt64) (side : Side) : Slots :=
  #[words xs,word key,word side.limit,none]

def result (xs : Words) (key : UInt64) (side : Side) : Slots :=
  #[words xs,word key,word side.limit,word (side.position xs key).toUInt64]

private theorem load (fit : fits xs) (h : n < xs.size)
    (src : readWords s 0 = .ok xs) (idx : readArg s a = .ok n.toUInt64) :
    runOp policy s mem (.load dst 0 a) = .ok ⟨true,s.set! dst (word xs[n]!),mem⟩ := by
  simp [runOp,src,idx,small fit (Nat.le_of_lt h),getElem?_pos xs n h,getElem!_pos xs n h,
    bind,Except.bind,pure,Except.pure]

private theorem select (k : Kernel proc l) (xs : Words) (key : UInt64) (side : Side) (pos size mid value : UInt64) (half : Option Value) :
    let t := Temp.mk (word (IR.Bin.order.eval value key)) half (word mid) (word value)
    runOp policy (slots l xs key side pos size t) mem (.select .lt 3 (.reg 4) (.reg 2) (.reg l.mid) (.reg 3)) =
      .ok ⟨true,slots l xs key side (if side.before value key then mid else pos) size t,mem⟩ := by
  let t := Temp.mk (word (IR.Bin.order.eval value key)) half (word mid) (word value)
  let s := slots l xs key side pos size t
  have order : readArg s (.reg 4) = .ok (IR.Bin.order.eval value key) := rfl
  have limit : readArg s (.reg 2) = .ok side.limit := rfl
  change runOp policy s mem _ = _
  by_cases test : side.before value key <;>
    simp only [runOp,order,limit,bind,Except.bind,limit_test,test,decide_true,decide_false,
      Bool.false_eq_true,↓reduceIte] <;> rcases k.layout with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem prelude (k : Kernel proc l) (xs : Words) (key : UInt64) (side : Side) (fit : fits xs) :
    exec p policy (fuel+3) (frame proc (inputs xs key side)) [] mem =
      run p policy proc mem fuel (if xs.size = 0 then 15 else 3) (slots l xs key side 0 xs.size.toUInt64 {}) := by
  let mid : Slots := #[words xs,word key,word side.limit,word 0,none,none,none,none,none]
  have test : IR.Cmp.eq.eval xs.size.toUInt64 0 = decide (xs.size = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [IR.Cmp.eval,← UInt64.toNat_inj,small fit (Nat.le_refl _)]
  rw [frame,entry_vacant_locals k.vacant]
  calc
    _ = run p policy proc mem (fuel+2) 1 mid := step (ok := true) (k.site 0) rfl
    _ = run p policy proc mem (fuel+1) 2 (slots l xs key side 0 xs.size.toUInt64 {}) :=
      step (ok := true) (k.site 1) (by rcases k.layout with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    _ = run p policy proc mem fuel (if IR.Cmp.eq.eval xs.size.toUInt64 0 then 15 else 3)
        (slots l xs key side 0 xs.size.toUInt64 {}) := step (k.site 2) rfl
    _ = _ := by simp [test]

private def choose (xs : Words) (key : UInt64) (side : Side) (pos size : Nat) :=
  let mid := pos + size/2
  if side.before xs[mid]! key then mid else pos

private theorem narrow (k : Kernel proc l) (xs : Words) (key : UInt64) (side : Side) (fit : fits xs)
    (pos size : Nat) (t : Temp) (more : 1 < size) (inside : pos + size ≤ xs.size) :
    ∃ t', run p policy proc mem (fuel+8) 3 (slots l xs key side pos.toUInt64 size.toUInt64 t) =
      run p policy proc mem fuel 3 (slots l xs key side (choose xs key side pos size).toUInt64
        (size-size/2).toUInt64 t') := by
  let half := size/2
  let mid := pos + half
  let v := xs[mid]!
  let t1 := {t with half := word half.toUInt64}
  let t2 := {t1 with mid := word mid.toUInt64}
  let t3 := {t2 with value := word v}
  let t4 := {t3 with order := word (IR.Bin.order.eval v key)}
  let s := slots l xs key side pos.toUInt64 size.toUInt64
  let chosen := (choose xs key side pos size).toUInt64
  have valid : mid < xs.size := by unfold mid half; omega
  have compare : IR.Cmp.lt.eval 1 size.toUInt64 = true := by
    simp [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,small fit (show size ≤ xs.size by omega),more]
  have shr : IR.Bin.shr.eval size.toUInt64 1 = half.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp [IR.Bin.eval,UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow,
      small fit (show size ≤ xs.size by omega),small fit (show half ≤ xs.size by omega),half]
  have add : IR.Bin.add.eval pos.toUInt64 half.toUInt64 = mid.toUInt64 := by
    simp [IR.Bin.eval,mid]
  have sub : IR.Bin.sub.eval size.toUInt64 half.toUInt64 = (size-half).toUInt64 := by
    have smaller := small fit (show half ≤ xs.size by omega)
    have larger := small fit (show size ≤ xs.size by omega)
    have le : half.toUInt64 ≤ size.toUInt64 := UInt64.le_iff_toNat_le.mpr (by omega)
    apply UInt64.toNat_inj.mp
    rw [IR.Bin.eval,UInt64.toNat_sub_of_le _ _ le,smaller,larger,small fit (by omega)]
  have picked : (if side.before v key then mid.toUInt64 else pos.toUInt64) = chosen := by
    change _ = (if side.before v key then mid else pos).toUInt64
    split <;> rfl
  let make := slots l xs key side
  rcases k.layout with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    refine ⟨t4,?_⟩
    calc
      run p policy proc mem (fuel+8) 3 (s t) = run p policy proc mem (fuel+7) 4 (s t) :=
        step (ok := true) (k.site 3) (by rw [← compare]; rfl)
      _ = run p policy proc mem (fuel+6) 5 (s t1) :=
        step (ok := true) (k.site 4) (by unfold t1; rw [← shr]; rfl)
      _ = run p policy proc mem (fuel+5) 6 (s t2) :=
        step (ok := true) (k.site 5) (by unfold t2; rw [← add]; rfl)
      _ = run p policy proc mem (fuel+4) 7 (s t3) :=
        step (ok := true) (k.site 6) (load fit valid rfl rfl)
      _ = run p policy proc mem (fuel+3) 8 (s t4) := step (ok := true) (k.site 7) rfl
      _ = run p policy proc mem (fuel+2) 9 (make chosen size.toUInt64 t4) :=
        step (ok := true) (k.site 8) (by rw [← picked]; exact select k ..)
      _ = run p policy proc mem (fuel+1) 10 (make chosen (size-half).toUInt64 t4) :=
        step (ok := true) (k.site 9) (by rw [← sub]; rfl)
      _ = _ := jump (k.site 10)

private theorem finish (k : Kernel proc l) (xs : Words) (key : UInt64) (side : Side) (fit : fits xs)
    (pos : Nat) (t : Temp) (inside : pos < xs.size) :
    ∃ t', run p policy proc mem (fuel+6) 3 (slots l xs key side pos.toUInt64 1 t) =
      .ok (.returned true (slots l xs key side
        (if side.before xs[pos]! key then pos+1 else pos).toUInt64 1 t'),mem) := by
  let v := xs[pos]!
  let mid := (pos+1).toUInt64
  let t1 := {t with value := word v}
  let t2 := {t1 with order := word (IR.Bin.order.eval v key)}
  let t3 := {t2 with mid := word mid}
  let s := slots l xs key side pos.toUInt64 1
  let chosen := (if side.before v key then pos+1 else pos).toUInt64
  have add : IR.Bin.add.eval pos.toUInt64 1 = mid := by simp [IR.Bin.eval,mid]
  have picked : (if side.before v key then mid else pos.toUInt64) = chosen := by
    unfold chosen; split <;> rfl
  let make := slots l xs key side
  rcases k.layout with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    refine ⟨t3,?_⟩
    calc
      run p policy proc mem (fuel+6) 3 (s t) = run p policy proc mem (fuel+5) 11 (s t) :=
        step (ok := false) (k.site 3) rfl
      _ = run p policy proc mem (fuel+4) 12 (s t1) := step (ok := true) (k.site 11) (load fit inside rfl rfl)
      _ = run p policy proc mem (fuel+3) 13 (s t2) := step (ok := true) (k.site 12) rfl
      _ = run p policy proc mem (fuel+2) 14 (s t3) :=
        step (ok := true) (k.site 13) (by unfold t3; rw [← add]; rfl)
      _ = run p policy proc mem (fuel+1) 15 (make chosen 1 t3) :=
        step (ok := true) (k.site 14) (by rw [← picked]; exact select k ..)
      _ = _ := ret (k.site 15)

private structure Interval (length cut pos size : Nat) : Prop where
  positive : 0 < size
  within : pos + size ≤ length
  left : pos ≤ cut
  right : cut ≤ pos + size

private theorem Interval.narrow {side : Side} (boundary : side.Boundary xs key cut)
    (h : Interval xs.size cut pos size) (more : 1 < size) :
    Interval xs.size cut (choose xs key side pos size) (size - size/2) := by
  obtain ⟨positive,within,left,right⟩ := h
  have atMid := boundary.2 (pos + size/2) (by omega)
  simp only [choose,←atMid]
  split <;> constructor <;> omega

private theorem Interval.last {side : Side} (boundary : side.Boundary xs key cut)
    (h : Interval xs.size cut pos 1) :
    (if side.before xs[pos]! key then pos + 1 else pos) = cut := by
  obtain ⟨positive,within,left,right⟩ := h
  have atPos := boundary.2 pos (by omega)
  simp only [←atPos]
  split <;> omega

private theorem loop (k : Kernel proc l) (fit : fits xs) (sorted : Sorted xs)
    (key : UInt64) (side : Side) (bits : Nat) (bound : size ≤ 2^bits)
    (range : Interval xs.size (side.position xs key) pos size) (t : Temp) :
    ∃ t', run p policy proc mem (8*bits+6) 3 (slots l xs key side pos.toUInt64 size.toUInt64 t) =
      .ok (.returned true (slots l xs key side (side.position xs key).toUInt64 1 t'),mem) := by
  have boundary := side.boundary sorted key
  have last (pos fuel : Nat) (t : Temp) (range : Interval xs.size (side.position xs key) pos 1) :
      ∃ t', run p policy proc mem (fuel+6) 3 (slots l xs key side pos.toUInt64 1 t) =
        .ok (.returned true (slots l xs key side (side.position xs key).toUInt64 1 t'),mem) := by
    have valid := range.within
    obtain ⟨u,eq⟩ := finish (p := p) (policy := policy) (mem := mem) (fuel := fuel)
      k xs key side fit pos t (by omega)
    exact ⟨u,by rwa [range.last boundary] at eq⟩
  induction bits generalizing pos size t with
  | zero =>
    have := range.positive
    have single : size = 1 := by omega
    subst size
    exact last pos 0 t range
  | succ n ih =>
    by_cases single : size = 1
    · subst size
      exact last pos _ t range
    have more : 1 < size := by have := range.positive; omega
    have next := range.narrow boundary more
    obtain ⟨u,advanced⟩ := narrow (fuel := 8*n+6) (p := p) (policy := policy) (mem := mem)
      k xs key side fit pos size t more range.within
    have half : size - size/2 ≤ 2^n := by rw [Nat.pow_succ] at bound; omega
    obtain ⟨v,e⟩ := ih half next u
    exact ⟨v,by rw [show 8*(n+1)+6 = (8*n+6)+8 by omega,advanced,e]⟩

/-- On any sorted span of at most 2^bits values representable by a word,
    the actual body returns the exact insertion point after at most
    8*bits+9 instructions. Caller inputs and memory are preserved. -/
theorem Kernel.executes (k : Kernel proc l) (xs : Words) (key : UInt64) (side : Side)
    (fit : fits xs) (sorted : Sorted xs) (bound : xs.size ≤ 2^bits) :
    Returns p policy (8*bits+9) (frame proc (inputs xs key side)) mem true (result xs key side) mem := by
  have start := prelude (p := p) (policy := policy) (fuel := 8*bits+6) (mem := mem) k xs key side fit
  by_cases emptySpan : xs.size = 0
  · simp only [emptySpan, ↓reduceIte] at start
    have done := start.trans (ret (k.site 15))
    exact ⟨_,done,by rw [result, empty side emptySpan]; rfl⟩
  simp only [emptySpan, ↓reduceIte] at start
  have full : Interval xs.size (side.position xs key) 0 xs.size :=
    ⟨Nat.pos_of_ne_zero emptySpan, by simp, Nat.zero_le _, by simpa using side.position_le xs key⟩
  obtain ⟨t,done⟩ := loop (p := p) (policy := policy) (mem := mem) k fit sorted key side bits bound full {}
  exact ⟨_,start.trans done,rfl⟩

end Vive.Core.Reference.Library.Search
