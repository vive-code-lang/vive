import Vive.Values.RangeReference

namespace Vive.Values.Clamped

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
  obtain ⟨x,l,next⟩ := bind_ok raw
  obtain ⟨y,r,done⟩ := bind_ok next
  cases done
  exact ⟨x,y,l,r,read_after_set read⟩

private theorem min_result {s : Slots} (raw : runOp policy s m (.select .lt d a b a b) = .ok out)
    (read : readArg out.slots (.reg d) = .ok v) :
    ∃ x y, readArg s a = .ok x ∧ readArg s b = .ok y ∧ v = (if x < y then x else y) := by
  obtain ⟨x,l,next⟩ := bind_ok raw
  obtain ⟨y,r,done⟩ := bind_ok next
  by_cases h : x < y <;> simp [Cmp.eval,h,l,r,bind,Except.bind,pure,Except.pure] at done <;>
    subst out <;> exact ⟨x,y,l,r,by simpa [h] using read_after_set read⟩

private theorem unchanged {s : Slots} (raw : runOp policy s m op = .ok out)
    (known : Range.writtenSlots out.ok op = some changed) (other : i ∉ changed) :
    readArg out.slots (.reg i) = readArg s (.reg i) := by
  simp [readArg,liveAt,Range.reference_writes raw known i other]

/-- Three ordinary machine instructions construct a clamped advance. Each
    read comes from an actual normal instruction result. A missing output
    slot cannot supply the final word. -/
theorem actual_advance {s : Slots} {base width cap room dst : Nat}
    (baseRoom : base ≠ room) (widthRoom : width ≠ room) (baseDst : base ≠ dst)
    (sub : runOp policy s m (.bin .sub room (.reg cap) (.reg base)) = .ok r)
    (pick : runOp policy r.slots m₂ (.select .lt dst (.reg width) (.reg room)
      (.reg width) (.reg room)) = .ok p)
    (add : runOp policy p.slots m₃ (.bin .add dst (.reg base) (.reg dst)) = .ok t)
    (found : readArg t.slots (.reg dst) = .ok final) :
    ∃ b w c, readArg s (.reg base) = .ok b ∧ readArg s (.reg width) = .ok w ∧
      readArg s (.reg cap) = .ok c ∧ final = advance b w c := by
  obtain ⟨b,step,bRead,stepRead,finalValue⟩ := bin_result add found
  obtain ⟨w,g,wRead,gRead,stepValue⟩ := min_result pick stepRead
  obtain ⟨c,old,cRead,oldRead,gapValue⟩ := bin_result sub gRead
  rw [unchanged pick (changed := [dst]) rfl (by simpa using baseDst),
      unchanged sub (changed := [room]) rfl (by simpa using baseRoom),oldRead] at bRead
  cases Except.ok.inj bRead
  rw [unchanged sub (changed := [room]) rfl (by simpa using widthRoom)] at wRead
  exact ⟨b,w,c,oldRead,wRead,cRead,by simpa [advance,Bin.eval,stepValue,gapValue] using finalValue⟩


private def targets (dst : Nat) : Instr → Bool
  | .jump dest => dest == dst
  | .step _ yes no => yes == dst || no == dst
  | _ => false

def incoming (proc : CheckedProc) (dst : Nat) : List Nat :=
  (List.range proc.code.size).filter fun src => (proc.code[src]?).any (targets dst)

private theorem lists_edge (edge : Range.RawStep proc policy src s dst t) : src ∈ incoming proc dst := by
  suffices h : ∃ instr, proc.code[src]? = some instr ∧ targets dst instr = true by
    obtain ⟨instr, atPC, target⟩ := h
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Array.getElem?_eq_some_iff.mp atPC).1, by simp [atPC,target]⟩
  cases edge with
  | jump atPC => exact ⟨_,atPC,by simp [targets]⟩
  | @op _ _ out _ _ atPC raw => exact ⟨_,atPC,by cases out.ok <;> simp [targets]⟩
  | windowRefused atPC => exact ⟨_,atPC,by simp [targets]⟩
  | call atPC ok _ => exact ⟨_,atPC,by cases ok <;> simp [targets]⟩

private theorem previous (nonentry : dst ≠ 0) (only : incoming proc dst = [src])
    (trace : Optimize.Visit (Range.RawStep proc policy) start dst t) :
    ∃ s, Optimize.Visit (Range.RawStep proc policy) start src s ∧ Range.RawStep proc policy src s dst t := by
  cases trace with
  | entry => contradiction
  | @next pc s _ _ prior edge =>
    have used := lists_edge edge
    rw [only] at used
    have same : pc = src := by simpa using used
    cases same
    exact ⟨s,prior,edge⟩

/-- A control-flow edge whose destination can be reached only through this
    instruction. Entry also has an implicit predecessor, so it cannot qualify. -/
structure Link (proc : CheckedProc) (dst : Nat) (op : Op) where
  pc : Nat
  yes : Nat
  no : Nat
  instruction : proc.code[pc]? = some (.step op yes no)
  nonentry : dst ≠ 0
  only : incoming proc dst = [pc]

private def isCall : Op → Bool
  | .call .. => true
  | _ => false

theorem Link.before {op : Op} (link : Link proc dst op) (ordinary : isCall op = false)
    (trace : Optimize.Visit (Range.RawStep proc policy) start dst t) :
    ∃ s m out, Optimize.Visit (Range.RawStep proc policy) start link.pc s ∧
      runOp policy s m op = .ok out ∧ out.slots = t ∧ (if out.ok then link.yes else link.no) = dst := by
  obtain ⟨s,prior,edge⟩ := previous link.nonentry link.only trace
  cases edge with
  | jump atPC => simp [link.instruction] at atPC
  | op atPC raw =>
    rw [link.instruction] at atPC
    obtain ⟨instr,yes,no⟩ := Instr.step.inj (Option.some.inj atPC)
    exact ⟨_,_,_,prior,instr.symm ▸ raw,rfl,by rw [yes,no]⟩
  | windowRefused atPC | call atPC _ _ =>
    rw [link.instruction] at atPC
    rw [(Instr.step.inj (Option.some.inj atPC)).1] at ordinary
    contradiction


inductive Scalar where
  | add (dst a b : Nat)
  | sub (dst a b : Nat)
  | minimum (dst a b : Nat)
  | lt (a b : Nat)
  deriving Repr

def Scalar.op : Scalar → Op
  | .add d a b => .bin .add d (.reg a) (.reg b)
  | .sub d a b => .bin .sub d (.reg a) (.reg b)
  | .minimum d a b => .select .lt d (.reg a) (.reg b) (.reg a) (.reg b)
  | .lt a b => .cmp .lt (.reg a) (.reg b)

private def decode (op : Op) : Option { f : Scalar // f.op = op } := match op with
  | .bin .add d (.reg a) (.reg b) => some ⟨.add d a b,rfl⟩
  | .bin .sub d (.reg a) (.reg b) => some ⟨.sub d a b,rfl⟩
  | .cmp .lt (.reg a) (.reg b) => some ⟨.lt a b,rfl⟩
  | .select .lt d (.reg a) (.reg b) (.reg yes) (.reg no) =>
      if same : a = yes ∧ b = no then some ⟨.minimum d a b,by simp [Scalar.op,same.1,same.2]⟩ else none
  | _ => none

def link? (proc : CheckedProc) (dst : Nat) : Option ((f : Scalar) × Link proc dst f.op) := do
  if nonentry : dst ≠ 0 then
    match only : incoming proc dst with
    | [pc] =>
      match found : proc.code[pc]? with
      | some (.step op yes no) =>
        let ⟨f,same⟩ ← decode op
        return ⟨f,⟨pc,yes,no,by simpa [same] using found,nonentry,only⟩⟩
      | _ => none
    | _ => none
  else none

structure Cut (proc : CheckedProc) (atPC : Nat) where
  base : Nat
  width : Nat
  cap : Nat
  room : Nat
  dst : Nat
  add : Link proc atPC (.bin .add dst (.reg base) (.reg dst))
  pick : Link proc add.pc (.select .lt dst (.reg width) (.reg room) (.reg width) (.reg room))
  sub : Link proc pick.pc (.bin .sub room (.reg cap) (.reg base))
  baseRoom : base ≠ room
  widthRoom : width ≠ room
  baseDst : base ≠ dst

def cut? (proc : CheckedProc) (pc : Nat) : Option (Cut proc pc) := do
  let ⟨.add dst base step, add⟩ ← link? proc pc | none
  let ⟨.minimum picked width room, pick⟩ ← link? proc add.pc | none
  let ⟨.sub gap cap fromSlot, sub⟩ ← link? proc pick.pc | none
  if slots : step = dst ∧ picked = dst ∧ gap = room ∧ fromSlot = base then
    if separate : base ≠ room ∧ width ≠ room ∧ base ≠ dst then
      return (by
        obtain ⟨rfl,rfl,rfl,rfl⟩ := slots
        exact ⟨_,_,_,_,_,add,pick,sub,separate.1,separate.2.1,separate.2.2⟩)
    else none
  else none

/-- Every visit to the end of a recognized cut ran its three instructions.
    Unwritten slots still describe the same words at the cut's entrance. -/
theorem Cut.before (cut : Cut proc pc) (trace : Optimize.Visit (Range.RawStep proc policy) start pc t) :
    ∃ s, Optimize.Visit (Range.RawStep proc policy) start cut.sub.pc s ∧
      (∀ i, i ≠ cut.dst → i ≠ cut.room → readArg t (.reg i) = readArg s (.reg i)) ∧
      ∀ final, readArg t (.reg cut.dst) = .ok final →
        ∃ b w c, readArg s (.reg cut.base) = .ok b ∧ readArg s (.reg cut.width) = .ok w ∧
          readArg s (.reg cut.cap) = .ok c ∧ final = advance b w c := by
  obtain ⟨sp,ma,a,vp,rawA,rfl,_⟩ := cut.add.before rfl trace
  obtain ⟨sr,mp,p,vr,rawP,rfl,_⟩ := cut.pick.before rfl vp
  obtain ⟨s,ms,r,visit,rawS,rfl,_⟩ := cut.sub.before rfl vr
  refine ⟨s,visit,?_,fun _ found => actual_advance cut.baseRoom cut.widthRoom cut.baseDst rawS rawP rawA found⟩
  intro i outside unused
  rw [unchanged rawA (changed := [cut.dst]) rfl (by simpa using outside),
    unchanged rawP (changed := [cut.dst]) rfl (by simpa using outside),
    unchanged rawS (changed := [cut.room]) rfl (by simpa using unused)]


structure Split (proc : CheckedProc) (pc : Nat) where
  right : Cut proc pc
  left : Cut proc right.sub.pc
  guard : Link proc left.sub.pc (.cmp .lt (.reg left.base) (.reg left.cap))
  refused : guard.no ≠ left.sub.pc
  sharedBase : right.base = left.dst
  sharedCap : right.cap = left.cap
  original : left.base ≠ right.dst ∧ left.base ≠ right.room
  capLeft : left.cap ≠ left.dst ∧ left.cap ≠ left.room
  capRight : left.cap ≠ right.dst ∧ left.cap ≠ right.room

def split? (proc : CheckedProc) (pc : Nat) : Option (Split proc pc) := do
  let right ← cut? proc pc
  let left ← cut? proc right.sub.pc
  let ⟨.lt a b,guard⟩ ← link? proc left.sub.pc | none
  if tests : a = left.base ∧ b = left.cap then
    if ok : guard.no ≠ left.sub.pc ∧ right.base = left.dst ∧ right.cap = left.cap ∧
        (left.base ≠ right.dst ∧ left.base ≠ right.room) ∧ (left.cap ≠ left.dst ∧ left.cap ≠ left.room) ∧
        (left.cap ≠ right.dst ∧ left.cap ≠ right.room) then
      return (by
        obtain ⟨rfl,rfl⟩ := tests
        obtain ⟨no,base,cap,original,capLeft,capRight⟩ := ok
        exact ⟨right,left,guard,no,base,cap,original,capLeft,capRight⟩)
    else none
  else none

private theorem lt_taken (raw : runOp policy s m (.cmp .lt a b) = .ok out) (ok : out.ok = true)
    (left : readArg out.slots a = .ok l) (right : readArg out.slots b = .ok r) : l < r := by
  obtain ⟨x,rx,next⟩ := bind_ok raw
  obtain ⟨y,ry,done⟩ := bind_ok next
  cases done
  simp_all [Cmp.eval]

/-- At an accepted call site all three readable boundaries are ordered, and
    their common observed upper bound still holds in the caller's frame. -/
theorem Split.bounds (p : Split proc pc) (trace : Optimize.Visit (Range.RawStep proc policy) start pc t)
    (first : readArg t (.reg p.left.base) = .ok lo)
    (middle : readArg t (.reg p.left.dst) = .ok mid)
    (stop : readArg t (.reg p.right.dst) = .ok hi)
    (limit : readArg t (.reg p.left.cap) = .ok cap) :
    lo ≤ mid ∧ mid ≤ hi ∧ hi ≤ cap := by
  obtain ⟨s₁,visit₁,keep₂,calc₂⟩ := p.right.before trace
  obtain ⟨b₂,w₂,c₂,bRead₂,_,cRead₂,hiEq⟩ := calc₂ _ stop
  rw [p.sharedBase] at bRead₂
  rw [p.sharedCap] at cRead₂
  obtain ⟨s₀,visit₀,keep₁,calc₁⟩ := p.left.before visit₁
  obtain ⟨b₁,w₁,c₁,bRead₁,_,cRead₁,midEq⟩ := calc₁ _ bRead₂
  obtain ⟨s,m,out,_,raw,atStart,taken⟩ := p.guard.before rfl visit₀
  have yes : out.ok = true := by
    cases h : out.ok <;> simp_all [p.refused]
  have lt : b₁ < c₁ := lt_taken raw yes (atStart ▸ bRead₁) (atStart ▸ cRead₁)
  rw [keep₂ _ p.original.1 p.original.2,keep₁ _ p.left.baseDst p.left.baseRoom,bRead₁] at first
  rw [keep₂ _ (p.sharedBase ▸ p.right.baseDst) (p.sharedBase ▸ p.right.baseRoom),bRead₂] at middle
  rw [keep₂ _ p.capRight.1 p.capRight.2,cRead₂] at limit
  rw [keep₁ _ p.capLeft.1 p.capLeft.2,cRead₁] at cRead₂
  have firstBound := advance_bounds (width := w₁) (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp lt)))
  have nextBound := advance_bounds (width := w₂) (midEq.symm ▸ firstBound.2)
  simpa only [← Except.ok.inj first,← Except.ok.inj middle,← Except.ok.inj limit,
    ← Except.ok.inj cRead₂,hiEq,midEq] using
    (show b₁ ≤ advance b₁ w₁ c₁ ∧ b₂ ≤ advance b₂ w₂ c₁ ∧ advance b₂ w₂ c₁ ≤ c₁ from
      ⟨firstBound.1,nextBound.1,nextBound.2⟩)


theorem Cut.result (c : Cut proc pc) (trace : Optimize.Visit (Range.RawStep proc policy) start pc t)
    (inside : c.dst < t.size) : ∃ v, readArg t (.reg c.dst) = .ok v := by
  obtain ⟨before,_,out,_,raw,rfl,_⟩ := c.add.before rfl trace
  obtain ⟨b,_,next⟩ := bind_ok raw
  obtain ⟨step,_,done⟩ := bind_ok next
  cases done
  have valid : c.dst < before.size := by simpa [Array.set!_eq_setIfInBounds] using inside
  exact ⟨b + step,by simp [readArg,liveAt,Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds_self_of_lt valid,bind,Except.bind,pure,Except.pure,Bin.eval]⟩

theorem Split.values (p : Split proc pc) (trace : Optimize.Visit (Range.RawStep proc policy) start pc t)
    (inside : p.right.dst < t.size) :
    ∃ lo mid hi cap, readArg t (.reg p.left.base) = .ok lo ∧
      readArg t (.reg p.left.dst) = .ok mid ∧ readArg t (.reg p.right.dst) = .ok hi ∧
      readArg t (.reg p.left.cap) = .ok cap ∧ lo ≤ mid ∧ mid ≤ hi ∧ hi ≤ cap := by
  obtain ⟨hi,hiRead⟩ := p.right.result trace inside
  obtain ⟨s₁,v₁,k₂,calc₂⟩ := p.right.before trace
  obtain ⟨mid,_,cap,mid₁,_,cap₁,_⟩ := calc₂ hi hiRead
  rw [p.sharedBase] at mid₁
  rw [p.sharedCap] at cap₁
  obtain ⟨_,_,k₁,calc₁⟩ := p.left.before v₁
  obtain ⟨lo,_,_,lo₀,_,_,_⟩ := calc₁ mid mid₁
  have loRead : readArg t (.reg p.left.base) = .ok lo := by
    rw [k₂ _ p.original.1 p.original.2,k₁ _ p.left.baseDst p.left.baseRoom,lo₀]
  have midRead : readArg t (.reg p.left.dst) = .ok mid := by
    rw [k₂ _ (p.sharedBase ▸ p.right.baseDst) (p.sharedBase ▸ p.right.baseRoom),mid₁]
  have capRead : readArg t (.reg p.left.cap) = .ok cap := by rw [k₂ _ p.capRight.1 p.capRight.2,cap₁]
  exact ⟨lo,mid,hi,cap,loRead,midRead,hiRead,capRead,p.bounds trace loRead midRead hiRead capRead⟩

end Vive.Values.Clamped
