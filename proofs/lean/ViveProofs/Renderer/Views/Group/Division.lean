-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Products
import ViveProofs.Renderer.Views.Division
import ViveProofs.Renderer.Views.Projection.Effect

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
variable {t : C.Views.Division} {mode : Option (ViewC.Projection.Body cfg f)}

private def value (mode : Option (ViewC.Projection.Body cfg f)) (i : Nat) (n : UInt64) :=
  if mode.isSome then C.Views.convert (C.Views.word32 f.worker.vars i) n else n

private theorem assign (mode : Option (ViewC.Projection.Body cfg f)) (i : Nat) (n : UInt64) :
    representedBy mode (s.set! i (some (.word n))) = (representedBy mode s).set! i (some (.word (value mode i n))) := by
  cases mode with
  | none => rfl
  | some _ =>
    simp only [representedBy,Projection.represented,WordDemand.project_set]
    simp [WordDemand.projectCell,value]

private theorem snapshots (cur : Current im notes policy scope m f start pc s c loc mode)
    (site : f.proc.code[pc]? = some (.step (.divmod q r x y) yes no))
    (left : readArg s x = .ok a) (right : readArg s y = .ok b) :
    readArg (representedBy mode s) x = .ok a ∧ readArg (representedBy mode s) y = .ok b := by
  cases mode with
  | none => exact ⟨left,right⟩
  | some body =>
    have h := body.width site
    simp only [WordDemand.valid,WordDemand.reads,Option.any_some,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at h
    have a_ := WordDemand.operand_on_visit _ cur.history.toRaw left h.1 trivial
    have b_ := WordDemand.operand_on_visit _ cur.history.toRaw right h.2 trivial
    exact ⟨a_ ▸ WordDemand.project_read _ left,b_ ▸ WordDemand.project_read _ right⟩

private theorem failure {w : C.Views.Worker} (ok : zeroEdge w y k t.zero) (read : readArg s y = .ok 0) :
    ∃ l, t.zero = some l ∧ C.Views.Control.Attached w l k := by
  cases test_ : t.zero with
  | none =>
    rw [test_] at ok
    exact ((Words.Division.compatible read).2 ok rfl).elim
  | some l => exact ⟨l,rfl,by simpa [zeroEdge,test_] using ok⟩

private def write (c : C.Views.Slots) (i : Nat) (dst : Option C.Scalar.Place) (v : UInt64) :=
  if dst.isSome then c.set! i (some (.word v)) else c

private theorem placed_write (mode : Option (ViewC.Projection.Body cfg f)) (spec : placed mode.isSome f.worker i dst)
    (state : FrameStore f.worker m (representedBy mode s) c) (norm : C.Views.Normalized f.worker.vars c) (v : UInt64) :
    let out := write c i dst (value mode i v)
    Division.put f.worker.vars c dst v = some out ∧
      FrameStore f.worker m (representedBy mode (s.set! i (some (.word v)))) out ∧
      C.Views.Normalized f.worker.vars out := by
  rw [assign]
  cases dst with
  | none =>
    have dead : ¬Present (some ⟨f.worker.params.length,f.worker.vars⟩) i := by
      rintro (param | name)
      · exact Nat.not_lt.mpr spec.1 param
      · exact spec.2 name
    exact ⟨rfl,state.unavailable dead _,norm⟩
  | some p =>
    obtain ⟨idx,full⟩ := spec
    have eq : value mode i v = C.Views.convert (C.Views.word32 f.worker.vars i) v := by
      cases mode with
      | none => rw [full rfl]; rfl
      | some _ => rfl
    have put : C.Views.putWord f.worker.vars c p v = some (c.set! i (some (.word (value mode i v)))) := by
      simp [C.Views.putWord,eq,idx,state.physical_bound (number_bound idx),guard]
    exact ⟨put,state.updated (number_bound idx) .word,norm.put put⟩

private theorem previous {k home : Nat} (src : (write c i dst n)[k]? = some (some (.loan (some home) v))) :
    c[k]? = some (some (.loan (some home) v)) := by
  cases dst with
  | none => exact src
  | some p =>
    have bound : k < c.size := by simpa [write] using (Array.getElem?_eq_some_iff.mp src).1
    have ne : i ≠ k := by rintro rfl; simp [write,bound] at src
    simpa [write,ne] using src

private theorem kept {projected : Bool} {w : C.Views.Worker} {k : Nat} (loc : placed projected w i dst)
    (safe : dst.bind (C.Views.scalar? w.vars) ≠ some k) : (write c i dst n)[k]? = c[k]? := by
  cases dst with
  | none => rfl
  | some p =>
    have ne : i ≠ k := by simpa [loc.1] using safe
    simp [write,ne]

private theorem retained {vars : C.Views.Vars} (m : Memory) (c : C.Views.Slots) (i : Nat) (dst : Option C.Scalar.Place) (v : UInt64) :
    Within (footprint vars (write c i dst v)) (footprint vars c) := by
  cases dst
  · exact fun _ _ h => h
  · exact (Effects.assign (m:=m) i v).permits

theorem division {words : ScalarC.Workers.Bounds f.proc} (typed : Core.Typing.WellTyped p root notes)
    (cur : Current im notes policy scope m f start pc s c loc mode) (stack : Stack im notes policy scope m f start ks ls)
    (edits : Confined scope initial m) (site : f.proc.code[pc]? = some (.step (.divmod q r x y) yes no))
    (fetch : f.worker.fetch loc = some (.calculation (.division t))) (spec : Divides words pc mode.isSome f.worker q r x y yes no t) :
    ∃ next, Machine.advance p policy ⟨f.proc,pc,s⟩ ks m = .ok next ∧
      Related im notes policy scope initial next (calculate (.division t) f.worker ⟨loc,c,m.regions⟩ ls) := by
  obtain ⟨_,raw,act⟩ := activeStep (m:=m) (op := .divmod _ _ _ _) rfl typed (dispatch im typed) cur.typed site
  obtain ⟨a,left,tail⟩ := Result.bind_ok raw
  obtain ⟨b,right,_⟩ := Result.bind_ok tail
  obtain ⟨width,l,v,quot,rem,then_,else_⟩ := spec
  obtain ⟨a_,b_⟩ := snapshots cur site left right
  have first := cur.storage.arg a_ l
  have second := cur.storage.arg b_ v
  obtain ⟨al,bl⟩ := Words.Division.limits (words.get.upper_on_visit cur.history.toRaw) width left right
  by_cases zero : b = 0
  · have ran : runOp policy s m (.divmod q r x y) = .ok ⟨false,s,m⟩ := by
      simp [runOp,left,right,zero,bind,Except.bind,pure,Except.pure]
    cases Except.ok.inj (ran.symm.trans raw)
    obtain ⟨label,guard_,live⟩ := failure else_ (zero ▸ right)
    have edge : label ∈ (C.Views.Block.calculation (.division t)).targets := by simp [C.Views.Block.targets,C.Views.Calculation.targets,guard_]
    have next : Current im notes policy scope m f start no s c label mode :=
      ⟨cur.member,carryExtent cur.gates fetch edge rfl,cur.received,live,act,.op cur.history site ran,
        Loans.stay fetch edge cur.pins,cur.normalized,cur.storage,cur.permits,cur.advanceOrdinal fetch edge rfl (.op site ran),cur.retain fetch edge rfl⟩
    refine ⟨_,Library.advance_step site ran,?_⟩
    rw [calculate,C.Views.Calculation.step,Division.refuses first second al bl zero guard_]
    exact .next next stack edits
  let after := Words.Division.values s q r a b
  have ran : runOp policy s m (.divmod q r x y) = .ok ⟨true,after,m⟩ := by
    simp [runOp,left,right,zero,bind,Except.bind,pure,Except.pure,after,Words.Division.values]
  cases Except.ok.inj (ran.symm.trans raw)
  let mid := write c q t.quotient (value mode q (a/b))
  let out := write mid r t.remainder (value mode r (a%b))
  obtain ⟨step₁,stored,norm⟩ := placed_write mode quot cur.storage cur.normalized (a/b)
  obtain ⟨step₂,finished,normal⟩ := placed_write mode rem stored norm (a%b)
  have stable : Motion.Stable f.worker.vars (.calculation (.division t)) c out := by
    intro home safe
    have same : t.quotient.bind (C.Views.scalar? f.worker.vars) ≠ some home ∧
        t.remainder.bind (C.Views.scalar? f.worker.vars) ≠ some home := by
      simpa [C.Views.Loans.touched,C.Views.Calculation.touched] using safe
    exact (kept rem same.2).trans (kept quot same.1)
  have pinned : Loans.Pinned f.worker t.finish out :=
    ⟨fun {_ home _} src => Loans.carry fetch (.head _) (cur.pins.bound (previous (previous src))) (stable home)⟩
  have done : Current im notes policy scope m f start yes after out t.finish mode :=
    ⟨cur.member,carryExtent cur.gates fetch (.head _) rfl,cur.received,then_,act,.op cur.history site ran,pinned,
      normal,finished,
      ((retained m mid r t.remainder (value mode r (a%b))).trans (retained m c q t.quotient (value mode q (a/b)))).trans cur.permits,cur.advanceOrdinal fetch (.head _) rfl (.op site ran),cur.keep fetch (.head _) rfl stable⟩
  refine ⟨_,Library.advance_step site ran,?_⟩
  rw [calculate,C.Views.Calculation.step,Division.writes first second al bl zero step₁ step₂]
  exact .next done stack edits

end ViveProofs.Renderer.Views.Group
