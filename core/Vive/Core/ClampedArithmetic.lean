import Vive.Core.RangeReference

namespace Vive.Core.Clamped

/-- Advance by at most the unsigned distance left in the interval. -/
def advance (base width cap : UInt64) : UInt64 :=
  let room := cap - base
  base + (if width < room then width else room)

theorem advance_bounds (h : base ≤ cap) :
    base ≤ advance base width cap ∧ advance base width cap ≤ cap := by
  let step := if width < cap - base then width else cap - base
  have gap := UInt64.toNat_sub_of_le cap base h
  have delta : step.toNat ≤ cap.toNat - base.toNat := by
    dsimp only [step]
    split
    · rename_i chosen
      have smaller := UInt64.lt_iff_toNat_lt.mp chosen
      omega
    · omega
  have ordered := UInt64.le_iff_toNat_le.mp h
  have endSmall := UInt64.toNat_lt cap
  have fits : base.toNat + step.toNat < 2^64 := by omega
  change base ≤ base + step ∧ base + step ≤ cap
  simp only [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt fits]
  omega

/-- Successive independent widths cannot escape the same upper bound, even at UInt64.max. -/
theorem ordered_split (h : base ≤ cap) :
    let middle := advance base leftWidth cap
    let stop := advance middle rightWidth cap
    base ≤ middle ∧ middle ≤ stop ∧ stop ≤ cap := by
  have first := advance_bounds (width := leftWidth) h
  have second := advance_bounds (width := rightWidth) first.2
  exact ⟨first.1,second.1,second.2⟩

open Reference

private theorem read_after_set {s : Slots} {d : Nat} {v w : UInt64}
    (read : readArg (s.set! d (some (.word v))) (.reg d) = .ok w) : w = v := by
  by_cases inside : d < s.size
  · simpa [readArg,liveAt,Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds_self_of_lt inside,bind,Except.bind,pure,Except.pure] using read.symm
  · simp [readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self,inside,
      bind,Except.bind] at read

private theorem bin_result {s : Slots} (raw : runOp policy s m (.bin fn d a b) = .ok out)
    (read : readArg out.slots (.reg d) = .ok v) :
    ∃ x y, readArg s a = .ok x ∧ readArg s b = .ok y ∧ v = fn.eval x y := by
  obtain ⟨x,l,next⟩ := Result.bind_ok raw
  obtain ⟨y,r,done⟩ := Result.bind_ok next
  cases done
  exact ⟨x,y,l,r,read_after_set read⟩

/-- Both unsigned comparison spellings select the same mathematical minimum. -/
inductive OrderTest where
  | strict | inclusive
  deriving DecidableEq, Repr

def OrderTest.cmp : OrderTest → Cmp
  | .strict => .lt
  | .inclusive => .le

def OrderTest.ofCmp? (cmp : Cmp) : Option { t : OrderTest // t.cmp = cmp } :=
  match cmp with
  | .lt => some ⟨.strict,rfl⟩
  | .le => some ⟨.inclusive,rfl⟩
  | .eq => none

def operands (swapped : Bool) (a b : Arg) : Arg × Arg := if swapped then (b,a) else (a,b)

def sum (swapped : Bool) (d : Nat) (a b : Arg) : Op :=
  let p := operands swapped a b
  .bin .add d p.1 p.2

def minimum (test : OrderTest) (swapped : Bool) (d : Nat) (a b : Arg) : Op :=
  let p := operands swapped a b
  .select test.cmp d p.1 p.2 p.1 p.2

private def smaller (x y : UInt64) := if x < y then x else y

private theorem smaller_comm (x y : UInt64) : smaller x y = smaller y x := by
  simp only [smaller,UInt64.lt_iff_toNat_lt]
  split <;> split <;> first | rfl | exact UInt64.toNat_inj.mp (by omega)

private theorem ordered_min (t : OrderTest) (x y : UInt64) :
    (if t.cmp.eval x y then x else y) = smaller x y := by
  cases t with
  | strict => simp [OrderTest.cmp,IR.Cmp.eval,smaller]
  | inclusive =>
    simp only [OrderTest.cmp,IR.Cmp.eval,decide_eq_true_eq,smaller,UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt]
    split <;> split <;> first | rfl | exact UInt64.toNat_inj.mp (by omega)

private theorem select_result {s : Slots} (raw : runOp policy s m (.select cmp d a b a b) = .ok out)
    (read : readArg out.slots (.reg d) = .ok v) :
    ∃ x y, readArg s a = .ok x ∧ readArg s b = .ok y ∧ v = (if cmp.eval x y then x else y) := by
  obtain ⟨x,l,next⟩ := Result.bind_ok raw
  obtain ⟨y,r,done⟩ := Result.bind_ok next
  by_cases h : cmp.eval x y = true <;> simp [h,l,r,bind,Except.bind,pure,Except.pure] at done <;>
    subst out <;> exact ⟨x,y,l,r,by simpa [h] using read_after_set read⟩

private theorem minimum_result {s : Slots} (raw : runOp policy s m (minimum test swapped d a b) = .ok out)
    (read : readArg out.slots (.reg d) = .ok v) :
    ∃ x y, readArg s a = .ok x ∧ readArg s b = .ok y ∧ v = smaller x y := by
  cases swapped with
  | false =>
    obtain ⟨x,y,left,right,value⟩ := select_result raw read
    exact ⟨x,y,left,right,value.trans (ordered_min test x y)⟩
  | true =>
    obtain ⟨y,x,right,left,value⟩ := select_result raw read
    exact ⟨x,y,left,right,(value.trans (ordered_min test y x)).trans (smaller_comm y x)⟩

private theorem sum_result {s : Slots} (raw : runOp policy s m (sum swapped d a b) = .ok out)
    (read : readArg out.slots (.reg d) = .ok v) :
    ∃ x y, readArg s a = .ok x ∧ readArg s b = .ok y ∧ v = x + y := by
  cases swapped with
  | false =>
    obtain ⟨x,y,left,right,value⟩ := bin_result raw read
    exact ⟨x,y,left,right,value⟩
  | true =>
    obtain ⟨y,x,right,left,value⟩ := bin_result raw read
    exact ⟨x,y,left,right,value.trans (UInt64.add_comm y x)⟩

theorem unchanged {s : Slots} (raw : runOp policy s m op = .ok out)
    (known : Range.writtenSlots out.ok op = some changed) (other : i ∉ changed) :
    readArg out.slots (.reg i) = readArg s (.reg i) := by
  simp [readArg,liveAt,Range.reference_writes raw known i other]

/-- Three ordinary machine instructions construct a clamped advance. Each
    read comes from an actual normal instruction result. A missing output
    slot cannot supply the final word. -/
theorem actual_advance {s : Slots} {base cap room dst : Nat} {width : Arg}
    (baseRoom : base ≠ room) (widthRoom : width ≠ .reg room) (baseDst : base ≠ dst)
    (sub : runOp policy s m (.bin .sub room (.reg cap) (.reg base)) = .ok r)
    (pick : runOp policy r.slots m₂ (minimum test pickSwap dst width (.reg room)) = .ok p)
    (add : runOp policy p.slots m₃ (sum addSwap dst (.reg base) (.reg dst)) = .ok t)
    (found : readArg t.slots (.reg dst) = .ok final) :
    ∃ b w c, readArg s (.reg base) = .ok b ∧ readArg s width = .ok w ∧
      readArg s (.reg cap) = .ok c ∧ final = advance b w c := by
  obtain ⟨b,step,bRead,stepRead,finalValue⟩ := sum_result add found
  obtain ⟨w,g,wRead,gRead,stepValue⟩ := minimum_result pick stepRead
  obtain ⟨c,old,cRead,oldRead,gapValue⟩ := bin_result sub gRead
  rw [unchanged pick (changed := [dst]) (by cases pickSwap <;> rfl) (by simpa using baseDst),
      unchanged sub (changed := [room]) rfl (by simpa using baseRoom),oldRead] at bRead
  cases Except.ok.inj bRead
  have kept : readArg r.slots width = readArg s width := by
    cases width with
    | lit => rfl
    | reg i => exact unchanged sub (changed := [room]) rfl (by simpa using widthRoom)
  rw [kept] at wRead
  exact ⟨b,w,c,oldRead,wRead,cRead,by simpa [advance,smaller,IR.Bin.eval,stepValue,gapValue] using finalValue⟩

end Vive.Core.Clamped
