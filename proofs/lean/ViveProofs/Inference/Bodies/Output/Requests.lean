-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Output.ReadOnly
import ViveProofs.Inference.Bodies.Setup.Order
import ViveProofs.Inference.Templates.Usage

/-! Bodies in the ordinary grammar select only shared procedures.
    No specialization request enters their queue, so successful
    expansion returns precisely the inferred rows in order. -/
namespace ViveProofs.Inference.Bodies.Output
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)
open Headers (specification)
open Inference.Templates (Table Visible Demanded checkUsed)

theorem produced_requests (creation : Group.Builds q work) (fresh_ : FreshBody q) (ok : Parser.Reads (Group.solve work) q rows z) :
    z.templateCalls = q.templateCalls := by
  obtain ⟨mid,build,check_⟩ := (Group.stages ..).mp ok
  unfold Group.Builds at creation
  change work.mapM infer q = _ at build
  rw [build] at creation
  obtain ⟨_,h⟩ := creation
  have empty := h.state.same.defaults.trans fresh_.noHints
  exact (closed check_ empty).requests.trans h.state.same.requests

theorem requests (src : Group.Profile allowed q work) (fresh_ : FreshBody q) (ok : Parser.Reads (Group.solve work) q rows z) :
    z.templateCalls = q.templateCalls :=
  produced_requests (Group.generates src) fresh_ ok

theorem empty (supply : Headers.Supplies work env ts answer) (src : Setup.Profile (specification work env ts) work answer)
    (run : Setup.Computes work env ext ts rows out) : out.templateCalls = #[] := by
  obtain ⟨checker,z,prep,load,read⟩ := run
  have ins := Setup.installation (Headers.prepared prep).catalog load
  have answer_ := Setup.answers supply prep load
  have initial := congrArg Problem.templateCalls (Setup.background prep ins)
  exact (requests (Setup.profile prep ins answer_ src) (Setup.fresh prep ins) read).trans initial

private theorem stop (units ts plan) (none_ : q.templateCalls = #[]) : Instances.step units ts plan q = .ok (.done plan) q := by
  unfold Instances.step
  dsimp only [Bind.bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get]
  simp [none_]
  rfl

theorem stopped (units ts plan) (none_ : q.templateCalls = #[]) :
    Pass.Recursion.loop (Instances.step units ts) plan q = .ok plan q :=
  (ViveProofs.Parser.loop_iff ..).mpr (.done (stop units ts plan none_))

def publish (units : Array (String × ParsedModule)) (ts : Table) (pub : Visible) (rows : Array Inferred) :
    Solve (Array CheckedFunction × Visible) := do
  let plan ← Pass.Recursion.loop (Instances.step units ts) {rows}
  checkUsed ts plan.instantiated pub
  let functions ← plan.rows.mapM (plan.emit ts)
  return (functions,Std.HashSet.ofList plan.origins.keys)

theorem group_pass (units work ts pub) :
    solveGroup units work ts pub = (privateInputs (Headers.declarations work) >>= fun _ => Group.solve work >>= publish units ts pub) := by
  simp only [solveGroup,Group.solve,Headers.declarations,closeResult,publish,bind_assoc,pure_bind]
  rfl

def emitAll (ts : Table) (rows : Array Inferred) := rows.mapM (Instances.emit {rows} ts)

def noInstances := Std.HashSet.ofList ({} : Std.HashMap String TemplateOrigin).keys

theorem publish_iff (none_ : q.templateCalls = #[]) :
    Parser.Reads (publish units ts pub rows) q (fs,ns) z ↔
      Demanded ts pub [] ∧ Parser.Reads (emitAll ts rows) q fs z ∧ ns = noInstances := by
  let p : Instances := {rows}
  have ended := stopped units ts p none_
  have done_ (v z) : Parser.Reads (Pass.Recursion.loop (Instances.step units ts) {rows}) q v z ↔ v = p ∧ z = q := by
    unfold Parser.Reads
    rw [ended]
    simp [eq_comm]
  have used := Inference.Templates.used_iff (Inference.Templates.Links.empty rows) ts pub q
  unfold publish
  simp only [reads_bind,done_,and_assoc,exists_eq_left',ViveProofs.Parser.reads_pure]
  simp [p,used,emitAll,eq_comm,exists_and_left,exists_and_right,and_assoc]

  intro _
  constructor
  · rintro ⟨_,_,h,rfl,eq,rfl⟩
    exact ⟨h,eq⟩
  · rintro ⟨h,eq⟩
    exact ⟨_,_,h,rfl,eq,rfl⟩

end ViveProofs.Inference.Bodies.Output
