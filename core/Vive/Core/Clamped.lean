import Vive.Core.ReferenceHistory
import Vive.Core.ClampedArithmetic

namespace Vive.Core.Clamped
open Reference

private def targets (dst : Nat) : Instr → Bool
  | .jump dest => dest == dst
  | .step _ yes no => yes == dst || no == dst
  | _ => false

def incoming (proc : CheckedProc) (dst : Nat) : List Nat :=
  (List.range proc.code.size).filter fun src => (proc.code[src]?).any (targets dst)

private theorem lists_edge (edge : Reference.RawStep proc policy src s dst t) : src ∈ incoming proc dst := by
  suffices h : ∃ instr, proc.code[src]? = some instr ∧ targets dst instr = true by
    obtain ⟨instr, atPC, target⟩ := h
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Array.getElem?_eq_some_iff.mp atPC).1, by simp [atPC,target]⟩
  cases edge with
  | jump atPC => exact ⟨_,atPC,by simp [targets]⟩
  | @op _ _ out _ _ atPC raw => exact ⟨_,atPC,by cases out.ok <;> simp [targets]⟩
  | @scheduled _ _ _ ok _ atPC _ => exact ⟨_,atPC,by cases ok <;> simp [targets]⟩
  | denied atPC _ | windowRefused atPC => exact ⟨_,atPC,by simp [targets]⟩
  | call atPC ok _ => exact ⟨_,atPC,by cases ok <;> simp [targets]⟩

private theorem previous (nonentry : dst ≠ 0) (only : incoming proc dst = [src])
    (trace : Analysis.Visit (Reference.RawStep proc policy) start dst t) :
    ∃ s, Analysis.Visit (Reference.RawStep proc policy) start src s ∧ Reference.RawStep proc policy src s dst t := by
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

private def Link.rewriteOp {proc : CheckedProc} {dst : Nat} {op op' : Op}
    (link : Link proc dst op) (same : op = op') : Link proc dst op' :=
  ⟨link.pc,link.yes,link.no,by simpa only [same] using link.instruction,link.nonentry,link.only⟩

private def externalStep : Op → Bool
  | .call .. | .alloc .. | .fromWords .. | .reserve .. | .joinStart | .protocol _ | .choice | .bank .. => true
  | _ => false

theorem Link.before {op : Op} (link : Link proc dst op) (ordinary : externalStep op = false)
    (trace : Analysis.Visit (Reference.RawStep proc policy) start dst t) :
    ∃ s m out, Analysis.Visit (Reference.RawStep proc policy) start link.pc s ∧
      runOp policy s m op = .ok out ∧ out.slots = t ∧ (if out.ok then link.yes else link.no) = dst := by
  obtain ⟨s,prior,edge⟩ := previous link.nonentry link.only trace
  cases edge with
  | jump atPC => simp [link.instruction] at atPC
  | op atPC raw =>
    rw [link.instruction] at atPC
    obtain ⟨instr,yes,no⟩ := Vive.Core.IR.Instruction.step.inj (Option.some.inj atPC)
    exact ⟨_,_,_,prior,instr.symm ▸ raw,rfl,by rw [yes,no]⟩
  | scheduled atPC why | denied atPC why =>
    rw [link.instruction] at atPC
    rw [(Vive.Core.IR.Instruction.step.inj (Option.some.inj atPC)).1] at ordinary
    cases why <;> contradiction
  | windowRefused atPC | call atPC _ _ =>
    rw [link.instruction] at atPC
    rw [(Vive.Core.IR.Instruction.step.inj (Option.some.inj atPC)).1] at ordinary
    contradiction


inductive Scalar where
  | add (dst : Nat) (a b : Arg)
  | sub (dst a b : Nat)
  | minimum (test : OrderTest) (dst : Nat) (a b : Arg)
  | comparison (test : OrderTest) (a b : Nat)
  deriving Repr

def Scalar.op : Scalar → Op
  | .add d a b => .bin .add d a b
  | .sub d a b => .bin .sub d (.reg a) (.reg b)
  | .minimum t d a b => .select t.cmp d a b a b
  | .comparison t a b => .cmp t.cmp (.reg a) (.reg b)

private def decode (op : Op) : Option { f : Scalar // f.op = op } := match op with
  | .bin .add d a b => some ⟨.add d a b,rfl⟩
  | .bin .sub d (.reg a) (.reg b) => some ⟨.sub d a b,rfl⟩
  | .cmp cmp (.reg a) (.reg b) => do
    let ⟨test,same⟩ ← OrderTest.ofCmp? cmp
    return ⟨.comparison test a b,by simp [Scalar.op,same]⟩
  | .select cmp d a b yes no => do
    let ⟨test,same⟩ ← OrderTest.ofCmp? cmp
    if arms : a = yes ∧ b = no then
      return ⟨.minimum test d a b,by simp [Scalar.op,same,arms.1,arms.2]⟩
    else none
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

/-- Solve for the other operand of a commutative operation without
    prescribing which side of the source expression contains the known one. -/
private def other? (anchor left right : Arg) :
    Option ((a : Arg) × { swap : Bool // operands swap a anchor = (left,right) }) :=
  if matchRight : right = anchor then some ⟨left,false,by simp [operands,matchRight]⟩
  else if matchLeft : left = anchor then some ⟨right,true,by simp [operands,matchLeft]⟩
  else none

structure Cut (proc : CheckedProc) (atPC : Nat) where
  base : Nat
  width : Arg
  cap : Nat
  room : Nat
  dst : Nat
  addSwap : Bool
  test : OrderTest
  pickSwap : Bool
  add : Link proc atPC (sum addSwap dst (.reg base) (.reg dst))
  pick : Link proc add.pc (minimum test pickSwap dst width (.reg room))
  sub : Link proc pick.pc (.bin .sub room (.reg cap) (.reg base))
  baseRoom : base ≠ room
  widthRoom : width ≠ .reg room
  baseDst : base ≠ dst

def cut? (proc : CheckedProc) (pc : Nat) : Option (Cut proc pc) := do
  let ⟨.add dst a b,add⟩ ← link? proc pc | none
  let ⟨.minimum test picked x y,pick⟩ ← link? proc add.pc | none
  let ⟨.sub room cap base,sub⟩ ← link? proc pick.pc | none
  let ⟨other,addSwap,orderAdd⟩ ← other? (.reg dst) a b
  let ⟨width,pickSwap,orderPick⟩ ← other? (.reg room) x y
  if slots : picked = dst ∧ other = .reg base ∧ base ≠ room ∧ width ≠ .reg room ∧ base ≠ dst then
    return (by
      obtain ⟨rfl,rfl,br,wr,bd⟩ := slots
      let sumLink := add.rewriteOp (op' := sum addSwap picked (.reg base) (.reg picked))
        (by simp only [sum,orderAdd,Scalar.op])
      let pickLink := pick.rewriteOp (op' := minimum test pickSwap picked width (.reg room))
        (by simp only [minimum,orderPick,Scalar.op])
      exact ⟨base,width,cap,room,picked,addSwap,test,pickSwap,sumLink,pickLink,sub,br,wr,bd⟩)
  else none

/-- Every visit to the end of a recognized cut ran its three instructions.
    Unwritten slots still describe the same words at the cut's entrance. -/
theorem Cut.before (cut : Cut proc pc) (trace : Analysis.Visit (Reference.RawStep proc policy) start pc t) :
    ∃ s, Analysis.Visit (Reference.RawStep proc policy) start cut.sub.pc s ∧
      (∀ i, i ≠ cut.dst → i ≠ cut.room → readArg t (.reg i) = readArg s (.reg i)) ∧
      ∀ final, readArg t (.reg cut.dst) = .ok final →
        ∃ b w c, readArg s (.reg cut.base) = .ok b ∧ readArg s cut.width = .ok w ∧
          readArg s (.reg cut.cap) = .ok c ∧ final = advance b w c := by
  obtain ⟨sp,ma,a,vp,rawA,rfl,_⟩ := cut.add.before rfl trace
  obtain ⟨sr,mp,p,vr,rawP,rfl,_⟩ := cut.pick.before rfl vp
  obtain ⟨s,ms,r,visit,rawS,rfl,_⟩ := cut.sub.before rfl vr
  refine ⟨s,visit,?_,fun _ found => actual_advance cut.baseRoom cut.widthRoom cut.baseDst rawS rawP rawA found⟩
  intro i outside unused
  rw [unchanged rawA (changed := [cut.dst]) rfl (by simpa using outside),
    unchanged rawP (changed := [cut.dst]) rfl (by simpa using outside),
    unchanged rawS (changed := [cut.room]) rfl (by simpa using unused)]


private def comparison (t : OrderTest) (swapped : Bool) (base cap : Nat) : Op :=
  let p := operands swapped (.reg base) (.reg cap)
  .cmp t.cmp p.1 p.2

structure Guard (proc : CheckedProc) (dst base cap : Nat) where
  test : OrderTest
  swapped : Bool
  link : Link proc dst (comparison test swapped base cap)
  other : (if swapped then link.yes else link.no) ≠ dst

private def guard? (proc : CheckedProc) (dst base cap : Nat) : Option (Guard proc dst base cap) := do
  let ⟨.comparison test a b,link⟩ ← link? proc dst | none
  if forward : a = base ∧ b = cap ∧ link.no ≠ dst then
    return (by obtain ⟨rfl,rfl,h⟩ := forward; exact ⟨test,false,link,h⟩)
  else if reverse : a = cap ∧ b = base ∧ link.yes ≠ dst then
    return (by obtain ⟨rfl,rfl,h⟩ := reverse; exact ⟨test,true,link,h⟩)
  else none

private theorem cmp_result (raw : runOp policy s m (.cmp cmp a b) = .ok out)
    (left : readArg out.slots a = .ok l) (right : readArg out.slots b = .ok r) :
    out.ok = cmp.eval l r := by
  obtain ⟨x,rx,next⟩ := Result.bind_ok raw
  obtain ⟨y,ry,done⟩ := Result.bind_ok next
  cases done
  simp_all

private theorem Guard.ordered (g : Guard proc dst base cap)
    (visit : Analysis.Visit (Reference.RawStep proc policy) start dst s)
    (left : readArg s (.reg base) = .ok l) (right : readArg s (.reg cap) = .ok r) : l ≤ r := by
  obtain ⟨_,_,out,_,raw,rfl,taken⟩ := g.link.before rfl visit
  cases swapped : g.swapped with
  | false =>
    have other : g.link.no ≠ dst := by simpa only [swapped,Bool.false_eq_true,↓reduceIte] using g.other
    have yes : out.ok = true := by cases h : out.ok <;> simp_all [h]
    rw [swapped] at raw
    have truth := (cmp_result raw left right).symm.trans yes
    cases h : g.test <;> simp [h,OrderTest.cmp,IR.Cmp.eval,UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt] at truth ⊢ <;> omega
  | true =>
    have other : g.link.yes ≠ dst := by simpa only [swapped,↓reduceIte] using g.other
    have no : out.ok = false := by cases h : out.ok <;> simp_all [h]
    rw [swapped] at raw
    have truth := (cmp_result raw right left).symm.trans no
    cases h : g.test <;> simp [h,OrderTest.cmp,IR.Cmp.eval,UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt] at truth ⊢ <;> omega

structure Split (proc : CheckedProc) (pc : Nat) where
  right : Cut proc pc
  left : Cut proc right.sub.pc
  guard : Guard proc left.sub.pc left.base left.cap
  sharedBase : right.base = left.dst
  sharedCap : right.cap = left.cap
  original : left.base ≠ right.dst ∧ left.base ≠ right.room
  capLeft : left.cap ≠ left.dst ∧ left.cap ≠ left.room
  capRight : left.cap ≠ right.dst ∧ left.cap ≠ right.room

def split? (proc : CheckedProc) (pc : Nat) : Option (Split proc pc) := do
  let right ← cut? proc pc
  let left ← cut? proc right.sub.pc
  let guard ← guard? proc left.sub.pc left.base left.cap
  if ok : right.base = left.dst ∧ right.cap = left.cap ∧
      (left.base ≠ right.dst ∧ left.base ≠ right.room) ∧ (left.cap ≠ left.dst ∧ left.cap ≠ left.room) ∧
      (left.cap ≠ right.dst ∧ left.cap ≠ right.room) then
    return (by
      obtain ⟨base,cap,original,capLeft,capRight⟩ := ok
      exact ⟨right,left,guard,base,cap,original,capLeft,capRight⟩)
  else none

/-- At an accepted call site all three readable boundaries are ordered, and
    their common observed upper bound still holds in the caller's frame. -/
theorem Split.bounds (p : Split proc pc) (trace : Analysis.Visit (Reference.RawStep proc policy) start pc t)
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
  have ordered := p.guard.ordered visit₀ bRead₁ cRead₁
  rw [keep₂ _ p.original.1 p.original.2,keep₁ _ p.left.baseDst p.left.baseRoom,bRead₁] at first
  rw [keep₂ _ (p.sharedBase ▸ p.right.baseDst) (p.sharedBase ▸ p.right.baseRoom),bRead₂] at middle
  rw [keep₂ _ p.capRight.1 p.capRight.2,cRead₂] at limit
  rw [keep₁ _ p.capLeft.1 p.capLeft.2,cRead₁] at cRead₂
  have firstBound := advance_bounds (width := w₁) ordered
  have nextBound := advance_bounds (width := w₂) (midEq.symm ▸ firstBound.2)
  simpa only [← Except.ok.inj first,← Except.ok.inj middle,← Except.ok.inj limit,
    ← Except.ok.inj cRead₂,hiEq,midEq] using
    (show b₁ ≤ advance b₁ w₁ c₁ ∧ b₂ ≤ advance b₂ w₂ c₁ ∧ advance b₂ w₂ c₁ ≤ c₁ from
      ⟨firstBound.1,nextBound.1,nextBound.2⟩)


theorem Cut.result (c : Cut proc pc) (trace : Analysis.Visit (Reference.RawStep proc policy) start pc t)
    (inside : c.dst < t.size) : ∃ v, readArg t (.reg c.dst) = .ok v := by
  obtain ⟨before,_,out,_,raw,rfl,_⟩ := c.add.before rfl trace
  obtain ⟨b,_,next⟩ := Result.bind_ok raw
  obtain ⟨step,_,done⟩ := Result.bind_ok next
  cases done
  have valid : c.dst < before.size := by simpa [Array.set!_eq_setIfInBounds] using inside
  exact ⟨b + step,by simp [readArg,liveAt,Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds_self_of_lt valid,bind,Except.bind,pure,Except.pure,IR.Bin.eval]⟩

theorem Split.values (p : Split proc pc) (trace : Analysis.Visit (Reference.RawStep proc policy) start pc t)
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

end Vive.Core.Clamped
