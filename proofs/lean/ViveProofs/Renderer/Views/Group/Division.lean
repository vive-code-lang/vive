-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Products
import ViveProofs.Renderer.Views.Division

/-! A C division block represents one entire Reference divmod
    instruction. A refused divisor preserves both the caller
    frame and every byte in its input views. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Core Reference Native ViewC.Group
open C.Views.Program (calculate)
open Interleaving (Addresses Confined)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions}
  {cfg : Fields p root} {im : Image p root sym unit cfg extraRule}
variable {f : Member p unit.definitions} {scope : Addresses} {m initial : Memory} {pc : Nat}
variable {t : C.Views.Division}

private theorem failure {w : C.Views.Worker} (ok : zeroEdge w y k t.zero) (read : readArg s y = .ok 0) :
    ∃ l, t.zero = some l ∧ C.Views.Control.Attached w l k := by
  cases test_ : t.zero with
  | none =>
    rw [test_] at ok
    exact ((Words.Division.compatible read).2 ok rfl).elim
  | some l => exact ⟨l,rfl,by simpa [zeroEdge,test_] using ok⟩

private abbrev write (c : C.Views.Slots) (i : Nat) (n : UInt64) := c.set! i (some (.word n))

theorem division (typed : Core.Typing.WellTyped p root notes)
    (cur : Current im notes policy scope m f start pc s c loc) (stack : Stack im notes policy scope m f start ks ls)
    (edits : Confined scope initial m) (site : f.proc.code[pc]? = some (.step (.divmod q r x y) yes no))
    (fetch : f.worker.fetch loc = some (.calculation (.division t))) (spec : Divides f.worker q r x y yes no t) :
    ∃ next, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok next ∧
      Related im notes policy scope initial next (calculate (.division t) f.worker ⟨loc,c,m.regions⟩ ls) := by
  obtain ⟨_,raw,act⟩ := activeStep (m:=m) (op := .divmod _ _ _ _) rfl typed (dispatch im) cur.typed site
  obtain ⟨a,left,tail⟩ := Result.bind_ok raw
  obtain ⟨b,right,_⟩ := Result.bind_ok tail
  obtain ⟨l,v,quot,rem,then_,else_⟩ := spec
  have first := cur.storage.arg left l
  have second := cur.storage.arg right v
  by_cases zero : b = 0
  · have ran : runOp policy s m (.divmod q r x y) = .ok ⟨false,s,m⟩ := by
      simp [runOp,left,right,zero,bind,Except.bind,pure,Except.pure]
    cases Except.ok.inj (ran.symm.trans raw)
    obtain ⟨label,guard_,live⟩ := failure else_ (zero ▸ right)
    have edge : label ∈ (C.Views.Block.calculation (.division t)).targets := by simp [C.Views.Block.targets,C.Views.Calculation.targets,guard_]
    have next : Current im notes policy scope m f start no s c label :=
      ⟨cur.member,carryExtent cur.gates fetch edge rfl,cur.received,live,act,.op cur.history site ran,
        Loans.stay fetch edge cur.pins,cur.normalized,cur.storage,cur.permits⟩
    refine ⟨_,Library.advance_step site ran,?_⟩
    rw [calculate,C.Views.Calculation.step,Division.refuses first second zero guard_]
    exact .next next stack edits
  let after := Words.Division.values s q r a b
  have ran : runOp policy s m (.divmod q r x y) = .ok ⟨true,after,m⟩ := by
    simp [runOp,left,right,zero,bind,Except.bind,pure,Except.pure,after,Words.Division.values]
  cases Except.ok.inj (ran.symm.trans raw)
  obtain ⟨hi,place,one⟩ := Option.bind_eq_some.mp quot
  obtain ⟨lo,next,two⟩ := Option.bind_eq_some.mp rem
  let mid := write c q (a/b)
  let out := write mid r (a%b)
  have middle : Storage f.worker.vars.length m (s.set! q (some (.word (a/b)))) mid :=
    cur.storage.updated (number_bound (wide one).1) .word
  have step₁ := cur.storage.target one (a/b)
  have step₂ := middle.target two (a%b)
  have pinned : Loans.Pinned f.worker t.finish out := by
    apply pinned_pair cur.pins fetch (.head _)
    intro home kept
    simpa [C.Views.Loans.touched,C.Views.Calculation.touched,place,next,(wide one).1,(wide two).1] using kept
  have done : Current im notes policy scope m f start yes after out t.finish :=
    ⟨cur.member,carryExtent cur.gates fetch (.head _) rfl,cur.received,then_,act,.op cur.history site ran,pinned,
      C.Views.Normalized.put (C.Views.Normalized.put cur.normalized step₁) step₂,middle.updated (number_bound (wide two).1) .word,
      fun scope_ i h => cur.permits scope_ i ((Effects.assign (m:=m) q (a/b)).permits _ _ ((Effects.assign (m:=m) r (a%b)).permits _ _ h))⟩
  refine ⟨_,Library.advance_step site ran,?_⟩
  rw [calculate,C.Views.Calculation.step,Division.writes first second zero place next step₁ step₂]
  exact .next done stack edits

end ViveProofs.Renderer.Views.Group
