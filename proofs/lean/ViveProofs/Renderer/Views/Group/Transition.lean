-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Targets
import ViveProofs.Renderer.Views.Group.Calls
import ViveProofs.Renderer.Views.Group.Access
import ViveProofs.Renderer.Views.Group.Fields
import ViveProofs.Renderer.Views.Active

/-! A local C step carries the physical frame, descriptor extents
    and suspended stack to the next raw program counter. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views (Worker Block)
open C.Views.Control (target)
open Interleaving (Addresses Confined)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root} {im : Image p root sym unit cfg extraRule}
variable {f : Member p unit.definitions} {scope : Addresses} {m initial : Memory} {pc : Nat}

variable {mode : Option (ViewC.Projection.Body cfg f)}
variable (typed : Core.Typing.WellTyped p root notes)
variable (cur : Current im notes policy scope m f start pc s c loc mode)
variable (stack : Stack im notes policy scope m f start ks ls)
variable (edits : Confined scope initial m)

theorem advanced {get : C.Views.Program.Resolver} {w : Worker} {block : Block} (fetch : w.fetch l = some block)
    (eval : C.Views.Block.eval w.vars slots heap block = some (.running next)) :
    C.Views.Program.ordinary get w ⟨l,slots,heap⟩ ls = .go w next ls := by
  cases block
  case call => cases eval
  case calculation => cases eval
  case product => cases eval
  case counted => cases eval
  case bounded => cases eval
  case capacity => cases eval
  case tiled => cases eval
  all_goals simp [C.Views.Program.ordinary,fetch,C.Views.step,eval]

theorem direct {get : C.Views.Program.Resolver} {w : Worker} (run_ : w.fetch l = some b) (h : plain b) :
    C.Views.Program.advance get w ⟨l,c,heap⟩ ls = C.Views.Program.ordinary get w ⟨l,c,heap⟩ ls := by
  rw [C.Views.Program.advance,run_]
  cases b <;> try {first | rfl | contradiction}
  case calculation d => cases d <;> first | rfl | contradiction

abbrev Advances (_cur : Current im notes policy scope m f start pc s c loc mode)
    (_stack : Stack im notes policy scope m f start ks ls)
    (_edits : Confined scope initial m) (src : Result Machine.Next := Machine.advance p policy ⟨f.proc,pc,s⟩ ks m)
    (actual := C.Views.Program.advance (C.Views.Program.resolve unit.definitions) f.worker ⟨loc,c,m.regions⟩ ls) :=
  ∃ next, src = .ok next ∧ Related im notes policy scope initial next actual

abbrev Ordinary (cur : Current im notes policy scope m f start pc s c loc mode)
    (stack : Stack im notes policy scope m f start ks ls)
    (edits : Confined scope initial m) (src : Result Machine.Next := Machine.advance p policy ⟨f.proc,pc,s⟩ ks m) :=
  Advances cur stack edits src (C.Views.Program.ordinary (C.Views.Program.resolve unit.definitions) f.worker ⟨loc,c,m.regions⟩ ls)

theorem continuing {e : Effect} (fetch : f.worker.fetch loc = some rawBlock) (same : target rawBlock = b)
    (act : Typed.Active p root notes policy f.proc start (if e.ok then y else n) e.slots)
    (history : StagedPath p policy f.proc start (if e.ok then y else n) e.slots)
    (edge_ : RawStep f.proc policy pc s (if e.ok then y else n) e.slots)
    (go : src = .ok (Machine.Next.next ⟨f.proc,if e.ok then y else n,e.slots⟩ ks e.mem))
    (follow : Follows b f.worker.vars m c y n (display mode e) (some ⟨f.worker.params.length,f.worker.vars⟩)) : Ordinary cur stack edits src := by
  obtain ⟨out,run_,st,change_⟩ := follow
  simp only [display] at run_ st change_
  rw [←same] at run_
  obtain ⟨physical,eval,mark⟩ := Targets.running run_
  have modified := change_.bytes.weaken cur.permits
  obtain ⟨edge,upd⟩ := C.Views.Block.successor eval
  have pinned := Loans.changed fetch edge cur.pins (Member.anchors fetch) upd
  have current : Current im notes policy scope e.mem f start (if e.ok then y else n) e.slots out physical mode :=
    ⟨cur.member,continueAt cur.gates fetch eval,cur.received,nextLabel fetch eval mark,act,history,pinned,C.Views.Normalized.statement cur.normalized eval,st,fun r j h => cur.permits r j (change_.permits _ _ h),
      cur.advanceOrdinal fetch edge (Renderer.Views.Ordinal.primitive eval) edge_,cur.written fetch eval⟩
  refine ⟨_,go,?_⟩
  rw [advanced fetch eval]
  exact .next current (stack.after modified) (edits.trans modified)

include typed in
theorem transfer (ins : f.proc.code[pc]? = some (.step op y n)) (fetch : f.worker.fetch loc = some rawBlock) (same : target rawBlock = b)
    (good : atom op) (known : ∀ out, runOp policy s m op = .ok out → Follows b f.worker.vars m c y n (display mode out) (some ⟨f.worker.params.length,f.worker.vars⟩)) :
    Ordinary cur stack edits := by
  obtain ⟨e,raw,act⟩ := activeStep (m := m) good typed (dispatch im) cur.typed ins
  exact continuing cur stack edits fetch same act (cur.history.op ins raw) (.op ins raw) (Library.advance_step ins raw) (known e raw)

abbrev AdvancesWith (_cur : Current im notes policy scope m f start pc s c loc mode)
    (_stack : Stack im notes policy scope m f start ks ls) (_edits : Confined scope initial m) :=
  Advances _cur _stack _edits (ViveProofs.Optimization.BitDemand.advance cfg.read p policy ⟨f.proc,pc,s⟩ ks m)

abbrev OrdinaryWith (cur : Current im notes policy scope m f start pc s c loc mode)
    (stack : Stack im notes policy scope m f start ks ls) (edits : Confined scope initial m) :=
  Ordinary cur stack edits (ViveProofs.Optimization.BitDemand.advance cfg.read p policy ⟨f.proc,pc,s⟩ ks m)


end ViveProofs.Renderer.Views.Group
