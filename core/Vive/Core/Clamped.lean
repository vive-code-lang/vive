import Vive.Core.ReferenceFacts
import Vive.Analysis.Indexed.Matching
import Vive.Core.ReferenceFacts
import Vive.Core.ReferenceHistory
import Vive.Core.ClampedArithmetic

namespace Vive.Core.Clamped
open Reference

private theorem lists_edge (edge : Reference.RawStep proc policy src s dst t) : src ∈ incoming proc dst := by
  suffices h : ∃ instr, proc.code[src]? = some instr ∧ targets dst instr = true by
    obtain ⟨instr, atPC, target⟩ := h
    change src ∈ Analysis.Indexed.matching proc.code.toList (targets dst)
    rw [Analysis.Indexed.mem_matching]
    simpa [atPC] using target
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

/-- Every visit to the end of a recognized cut ran its three instructions.
    Unwritten slots still describe the same words at the cut's entrance. -/
theorem Cut.before (cut : Cut proc pc) (trace : Analysis.Visit (Reference.RawStep proc policy) start pc t) :
    ∃ s, Analysis.Visit (Reference.RawStep proc policy) start cut.sub.pc s ∧
      (∀ i, cut.keeps i → readArg t (.reg i) = readArg s (.reg i)) ∧
      ∀ final, readArg t (.reg cut.dst) = .ok final →
        ∃ b w c, readArg s (.reg cut.base) = .ok b ∧ readArg s cut.width = .ok w ∧
          readArg s (.reg cut.cap) = .ok c ∧ final = advance b w c := by
  obtain ⟨sp,ma,a,vp,rawA,rfl,_⟩ := cut.add.before rfl trace
  obtain ⟨sr,mp,p,vr,rawP,rfl,_⟩ := cut.pick.before rfl vp
  obtain ⟨s,ms,r,visit,rawS,rfl,_⟩ := cut.sub.before rfl vr
  refine ⟨s,visit,?_,fun _ found => actual_advance cut.keepBase.2.2 cut.widthRoom cut.keepBase.2.1 rawS rawP rawA found⟩
  intro i ⟨outside,other,unused⟩
  rw [unchanged rawA (changed := [cut.dst]) rfl (by simpa using outside),
    unchanged rawP (changed := [cut.picked]) rfl (by simpa using other),
    unchanged rawS (changed := [cut.room]) rfl (by simpa using unused)]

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

theorem Cut.result (c : Cut proc pc) (trace : Analysis.Visit (Reference.RawStep proc policy) start pc t)
    (inside : c.dst < t.size) : ∃ v, readArg t (.reg c.dst) = .ok v := by
  obtain ⟨before,_,out,_,raw,rfl,_⟩ := c.add.before rfl trace
  obtain ⟨b,_,next⟩ := Result.bind_ok raw
  obtain ⟨step,_,done⟩ := Result.bind_ok next
  cases done
  have valid : c.dst < before.size := by simpa [Array.set!_eq_setIfInBounds] using inside
  exact ⟨b + step,readArg_set_word_self valid _⟩

theorem Split.values (p : Split proc pc) (trace : Analysis.Visit (Reference.RawStep proc policy) start pc t)
    (inside : p.right.dst < t.size) :
    ∃ lo mid hi cap, readArg t (.reg p.left.base) = .ok lo ∧
      readArg t (.reg p.left.dst) = .ok mid ∧ readArg t (.reg p.right.dst) = .ok hi ∧
      readArg t (.reg p.left.cap) = .ok cap ∧ lo ≤ mid ∧ mid ≤ hi ∧ hi ≤ cap := by
  obtain ⟨hi,stop⟩ := p.right.result trace inside
  obtain ⟨s₁,visit₁,keep₂,calc₂⟩ := p.right.before trace
  obtain ⟨mid,w₂,cap,middle,_,limit,hiEq⟩ := calc₂ hi stop
  rw [p.sharedBase] at middle
  rw [p.sharedCap] at limit
  obtain ⟨s₀,visit₀,keep₁,calc₁⟩ := p.left.before visit₁
  obtain ⟨lo,w₁,n,first,_,baseCap,midEq⟩ := calc₁ mid middle
  have same : cap = n := Except.ok.inj (limit.symm.trans ((keep₁ _ p.capLeft).trans baseCap))
  subst n
  have bounds := advance_bounds (width := w₁) (p.guard.ordered visit₀ first baseCap)
  rw [← midEq] at bounds
  have last := advance_bounds (width := w₂) bounds.2
  rw [← hiEq] at last
  exact ⟨lo,mid,hi,cap,(keep₂ _ p.original).trans ((keep₁ _ p.left.keepBase).trans first),
    (keep₂ _ (p.sharedBase ▸ p.right.keepBase)).trans middle,stop,(keep₂ _ p.capRight).trans limit,bounds.1,last⟩

/-- At an accepted call site all three readable boundaries are ordered, and
    their common observed upper bound still holds in the caller's frame. -/
theorem Split.bounds (p : Split proc pc) (trace : Analysis.Visit (Reference.RawStep proc policy) start pc t)
    (first : readArg t (.reg p.left.base) = .ok lo)
    (middle : readArg t (.reg p.left.dst) = .ok mid)
    (stop : readArg t (.reg p.right.dst) = .ok hi)
    (limit : readArg t (.reg p.left.cap) = .ok cap) :
    lo ≤ mid ∧ mid ≤ hi ∧ hi ≤ cap := by
  obtain ⟨_,_,_,_,l,m,h,c,ordered⟩ := p.values trace (readArg_reg_inside stop)
  simp only [first,middle,stop,limit,Except.ok.injEq] at l m h c
  simpa only [l,m,h,c] using ordered

end Vive.Core.Clamped
