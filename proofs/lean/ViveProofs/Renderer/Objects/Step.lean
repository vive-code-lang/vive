-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Plain
import ViveProofs.Renderer.Objects.Byte
import ViveProofs.Renderer.Objects.Integer
import ViveProofs.Renderer.Views.Group.Expressions

namespace ViveProofs.Renderer.Objects
open Vive Core Reference Native ObjectC.Machine
open ScalarC.Workers (Formula Rendered)
open C.Objects.Machine (Block)
variable {ctx : Scope} {c : Cells} {s : Slots} {m : Memory}

theorem compute {plan : ScalarC.Workers.Bounds q} (h : Match ctx base m s c) (trace : Reference.History p policy q init pc s)
    (site : q.code[pc]? = some (.step (f.source d) yes no))
    (val : Words.Readable s f) (src : runOp policy s m (f.source d) = .ok out) (dst : ctx.wordResult plan yes d = some target)
    (chosen : Rendered q pc ctx.mixedWords (ctx.mixedWords false) f term) :
    Follows ctx base m c (writesSlot (f.source d)) out y n ((Block.assign target term y).eval ctx.vars c m.regions base) := by
  obtain ⟨num,value⟩ := Words.formula_reads_of val
  have reads : Words.OperandValues ctx.mixedWords (C.Objects.Machine.lookup ctx.vars c) s f :=
    fun _ _ _ _ arg read => h.wordArg read arg
  obtain ⟨ty,got⟩ := Words.Narrow.rendered_of (fun plan => plan.upper_on_visit trace.toRaw) reads
    (fun _ _ _ _ place read => (h.operand read place).imp fun _ v => v.1) chosen value
  have raw := src
  rw [Words.formula_run value] at src
  cases src
  have index_ : writesSlot (f.source d) = some d := by cases f <;> rfl
  rw [index_]
  unfold Scope.wordResult at dst
  split at dst
  · rename_i fits
    have inside := h.width.symm ▸ Nat.lt_of_lt_of_le (Scope.bound dst) h.fits
    have next := trace.toRaw.next (.op site raw)
    have cap := Words.Narrow.below (plan.get.upper_on_visit next) fits.2 (readArg_set_word_self inside num)
    obtain ⟨write_,keep⟩ := h.assign32 fits.1 dst cap
    refine ⟨_,?_,keep,id,.set trivial⟩
    simp [Block.eval,got,write_]
  · exact assigned h dst got

/-- A move clears the source in Reference. A copy retains it.
    The same C assignment represents both resulting slot maps. -/
private theorem sameNumber (h : Match ctx base m s c) (prior : Match ctx base m retained c)
    (live : liveAt s src = .ok v) (from_ : ctx.home src = some p) (to_ : ctx.home dst = some target)
    (read : ctx.cell k src) (write : ctx.cell k dst) :
    Follows ctx base m c (some dst) ⟨true,retained.set! dst (some v),m⟩ y n
      ((Block.assign target (.load (.outer p)) y).eval ctx.vars c m.regions base) := by
  obtain ⟨bits,holds,normal,loaded⟩ := h.number live read from_
  have cv : C.Objects.Machine.converted (C.Objects.Machine.ctype k) ((C.Objects.Machine.ctype k).convert bits.toNat) = .number bits := by
    rw [C.Objects.Machine.converted,convert_id (convert_range _ _),normal]
  have dest := prior.updated (Scope.bound to_) (by rw [write.1]; exact Holds.number holds normal)
  refine ⟨_,?_,dest,id,.set trivial⟩
  unfold ObjectC.Machine.Eval at loaded
  simp [Block.eval,loaded,C.Objects.Machine.put,Scope.typeAt write to_,cv,h.set to_]

theorem transfer (h : Match ctx base m s c) (trace : Reference.History p policy q init pc s)
    (typed : Core.Typing.WellTyped p root notes) (here : Typed.Active p root notes policy q init pc s)
    (site : q.code[pc]? = some (.step op y n)) (rule : Rule q pc ctx (.step op y n) b)
    (src : runOp policy s m op = .ok out) :
    Follows ctx base m c (writesSlot op) out (C.label y) (C.label n) (b.eval ctx.vars c m.regions base) := by
  cases rule with
  | assign from_ to_ read write kind =>
    rcases kind with rfl | rfl
    · obtain ⟨_,live,last⟩ := Result.bind_ok src
      cases last
      exact sameNumber h (h.clear _) live from_ to_ read write
    · obtain ⟨_,ran,last⟩ := Result.bind_ok src
      obtain ⟨_,live,stored⟩ := Result.bind_ok ran
      cases stored
      cases last
      exact sameNumber h h live from_ to_ read write
  | integer spec => exact integer h spec src
  | plain spec => exact plainStep h spec src
  | @decided f a z yes no target plan edge =>
    obtain ⟨x,left,more⟩ := Result.bind_ok src
    obtain ⟨v,right,done_⟩ := Result.bind_ok more
    cases done_
    have same := Words.decided_edge plan trace.toRaw edge left right
    subst target
    refine ⟨c,?_,h,id,.same⟩
    cases f.eval x v <;> rfl
  | load plan bound layout =>
    apply byteLoad h layout src (by simp)
    intro v i old read
    simp [C.Objects.Machine.possible,within trace plan bound old read]
  | object ok format found => exact h.object ok format found src
  | compute w place expr =>
    obtain ⟨dst,form,rfl⟩ := w
    exact compute h trace site (Views.Group.formulaReadable typed here form site) src place expr

end ViveProofs.Renderer.Objects
