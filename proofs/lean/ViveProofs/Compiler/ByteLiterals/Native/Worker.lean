-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Compiler.ByteLiterals.Native.Declaration
import ViveProofs.Compiler.ByteLiterals.Reference
import ViveProofs.Renderer.Lines
import ViveProofs.Renderer.Places
import ViveProofs.Renderer.Procedures
import ViveProofs.Diagnostics.Debug.Unit

/-! The complete rendered declaration for each literal local
    appears within its enclosing C worker. -/
namespace ViveProofs.Compiler.ByteLiterals.Native
open Vive.Core

open Vive.Core.Native
open Diagnostics.Debug.Definition
open Renderer.Places (SingleLine place digits_single)

theorem single (e : Emitter) (i : Nat) (b : ByteLiteral) (plain : b.linked = none) :
    (e.byteLiteralDecl i b).contains '\n' = false := by
  apply (Text.contains_false_iff ..).mpr
  have encoded : SingleLine (String.mk (b.data.toList.flatMap escape)) := by
    intro h
    obtain ⟨byte,_,hit⟩ := List.mem_flatMap.mp h
    exact no_newline byte hit
  rw [Emitter.byteLiteralDecl,plain,Vive.C.Octal.literal_eq]
  change SingleLine ("  vv_bytes " ++ e.place i ++ " = { (const uint8_t *)" ++
    ("\"" ++ String.mk (b.data.toList.flatMap escape) ++ "\"") ++ ", " ++ toString b.data.size ++ " };")
  repeat' first | exact encoded | exact (place e i).single | exact digits_single _ | apply SingleLine.append
  all_goals unfold SingleLine; decide

/-- Actual occurrence of the initializer in the text read by the C compiler. -/
def Present (e : Emitter) (i : Nat) (literal : ByteLiteral) (text : String) :=
  Includes (Renderer.Lines.preludeText e (e.byteLiteralDecl i literal)) text

theorem Present.linked (h : Present e i b text) (link : b.linked = some (symbol,extent)) :
    Includes (Renderer.Lines.preludeText e (linkedDeclaration (e.place i) symbol extent)) text := by
  simpa only [Present,emitted_linked e i b link] using h

theorem Present.read (h : Present e i b text) (plain : b.linked = none) :
    ∃ pos tail, readDeclaration (e.place i) (text.toList.drop pos) = some (b.data.toList,tail) := by
  simp only [Present,Renderer.Lines.preludeText,Vive.C.Statement.continueAt,
    single e i b plain,Bool.not_false,Bool.or_true,↓reduceIte,ite_self] at h
  obtain ⟨pre,post,rfl⟩ := h
  refine ⟨pre.toList.length,post.toList,?_⟩
  change readDeclaration _ ((pre.toList ++ _ ++ _).drop _) = _
  rw [List.append_assoc,List.drop_left]
  exact read_emitted e i b plain

/-- The local slot's initializer is present even when entries or
    cleanups are inserted and source directives are enabled. -/
theorem body (e : Emitter) {frame : Optimizer.Workers.SelectedFrame e.proc e.storedWords}
    (emitted : e.emitBody table code sites plans frame signature pre = .ok text)
    (here : e.proc.decl.locals[j]? = some slot) (literal : slot.byteLiteral = some b) :
    Present e (e.argumentCount+j) b text := by
  have numbered : (slot,j) ∈ e.proc.decl.locals.zipIdx := List.mem_zipIdx_iff_getElem?.mpr here
  unfold Emitter.emitBody at emitted
  obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
  obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
  obtain ⟨_,_,emitted⟩ := Result.bind_ok emitted
  cases Except.ok.inj emitted
  apply Renderer.Lines.prelude_text e
  simp only [List.mem_append,List.mem_map]
  refine .inl (.inl (.inl ⟨_,.inl (.inl (.inl (.inr ?_))),rfl⟩))
  exact List.mem_filterMap.mpr ⟨(slot,j),numbered,by simp [literal_source literal]⟩

theorem variant {w : WorkerPlan} {frame : Optimizer.Workers.SelectedFrame w.proc w.storedWords}
    (rendered : Produces w table code sites plans frame text)
    (here : w.proc.decl.locals[j]? = some slot) (literal : slot.byteLiteral = some b) :
    Present (variantFrame frame.variant w.toEmitter) (w.argumentCount+j) b text := by
  obtain ⟨_,_,_,emitted,incl⟩ := rendered
  exact Includes.trans (body _ emitted here literal) incl

/-- The worker uses its instruction body on this route. -/
def Ordinary (lowering : Lowering) (proc : CheckedProc) :=
  proc.decl.nativeLeaf = none ∧ (lowering.debugInfo.any (·.stepping) = true ∨
    lowering.graph.residentEdits.lookup proc.decl.name = none)

private theorem absent_resident (e : Emitter) (h : e.graph.residentEdits.lookup e.proc.decl.name = none) :
    e.residentBody? sig = .ok none := by
  unfold Emitter.residentBody?
  rw [h]
  cases e.banked <;> rfl

private theorem instructions {l : Lowering} {w : WorkerPlan}
    (member : w ∈ (l.planWorkers words kernels).workers)
    (route : Ordinary l w.proc) {j : Nat} (here : w.proc.decl.locals[j]? = some slot)
    (done : ({w with literalBytes := extra} : WorkerPlan).emit table sig sites = .ok text) :
    Diagnostics.Debug.Definition.Instructions {w with literalBytes := extra} table sites text := by
  have skip : ({w with literalBytes := extra} : WorkerPlan).toEmitter.linkedChoice? sig (fun _ => false) = none := by
    cases hs : w.proc.decl.locals with
    | nil => simp [hs] at here
    | cons h t => simp [Emitter.linkedChoice?,hs]
  rcases ordinary (w := {w with literalBytes := extra}) route.1 skip done with ⟨off,raw,used,_⟩ | ins
  · obtain ⟨f,_,rfl⟩ := List.mem_map.mp member
    rcases route.2 with step|absent
    · change l.debugInfo.any (·.stepping) = false at off
      rw [step] at off
      contradiction
    · change (l.emitter f.toFrame).residentBody? sig = .ok (some raw) at used
      change (l.emitter f.toFrame).graph.residentEdits.lookup (l.emitter f.toFrame).proc.decl.name = none at absent
      rw [absent_resident _ absent] at used
      cases Except.ok.inj used
  · exact ins

/-- Every selected variant contains a declaration for each literal
    slot of the original procedure at its original frame offset. -/
def Initializers (orig : CheckedProc) (w : WorkerPlan) (text : String) :=
  ∀ frame ∈ w.bodies, ∀ {j : Nat} {slot : Slot} {b : ByteLiteral},
    orig.decl.locals[j]? = some slot → slot.byteLiteral = some b →
      Present (variantFrame frame.variant (adjusted w).toEmitter) (orig.decl.args.length+j) b text

theorem Initializers.larger (ins : Initializers orig w text) (whole : Includes text unit) :
    Initializers orig w unit :=
  fun frame used _ _ _ hit literal => Includes.trans (ins frame used hit literal) whole

/-- Locate a complete worker definition that carries the literal
    locals of the input procedure, including context clones. -/
theorem definitions {l : Lowering} {tables : PreparedTables}
    (prep : Lowering.prepare g rootName stem watch fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (made : l.definitions root tables kernels wrappers = .ok defs)
    (kept : q ∈ l.graph.procs) (route : Ordinary l q) :
    ∃ p ∈ g.procs, q.decl = {p.decl with name := q.decl.name} ∧
      ∃ w ∈ (l.planWorkers (tables.words l.graph) kernels).workers, w.proc = q ∧
        w.bodies ≠ [] ∧ ∃ text ∈ defs, Initializers p w text := by
  obtain ⟨w,member,rfl,_⟩ := Renderer.Selection.covered (words := tables.words l.graph) (kernels := kernels) prep kept
  obtain ⟨p,orig,decl⟩ := Diagnostics.Debug.Optimization.source prep member
  obtain ⟨extra,sig,sites,_,text,_,_,emit,has,incl⟩ := Diagnostics.Debug.Unit.definition member route.1 made
  refine ⟨p,orig,decl,w,member,rfl,Renderer.Selection.available member,text,has,?_⟩
  intro frame used j slot b localSlot literal
  have eq : w.argumentCount = p.decl.args.length := by rw [Renderer.Selection.arity member,decl]
  have here : w.proc.decl.locals[j]? = some slot := by rwa [decl]
  obtain ⟨_,_,_,_,all⟩ := instructions member route here emit
  rw [←eq]
  have found := variant (all frame used) here literal
  exact Includes.trans found incl

theorem compiled {l : Lowering} {tables : PreparedTables}
    (prep : Lowering.prepare g rootName stem watch fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (made : l.render root tables kernels wrappers = .ok unit)
    (kept : q ∈ l.graph.procs) (route : Ordinary l q) :
    ∃ p ∈ g.procs, q.decl = {p.decl with name := q.decl.name} ∧
      ∃ w ∈ (l.planWorkers (tables.words l.graph) kernels).workers, w.proc = q ∧
        w.bodies ≠ [] ∧ Initializers p w unit.render := by
  have rendered := Exports.rendered_defs l made
  obtain ⟨p,orig,decl,w,member,same,live,txt,found,init⟩ := definitions prep rendered kept route
  exact ⟨p,orig,decl,w,member,same,live,init.larger ((joined (List.mem_append_right _ found) _).after _)⟩

open Reference

/-- Reparse the actual embedded declaration in a selected variant.
    Its bytes equal those of the original linked region and determine
    the outcome of every initial indexed octet load. -/
theorem Initializers.load {w : WorkerPlan} {frame : Optimizer.Workers.SelectedFrame w.proc w.storedWords}
    (init : Initializers orig w text) (chosen : frame ∈ w.bodies)
    (member : orig ∈ g.procs) (link : Linked g) (mem : Loaded g m)
    (at_ : orig.decl.locals[j]? = some slot) (literal : slot.byteLiteral = some b) (plain : b.linked = none)
    (arity : (args : Slots).size = orig.decl.args.length) (index : readArg (entrySlots orig args) arg = .ok i) :
    let emitter := variantFrame frame.variant (adjusted w).toEmitter
    let src := orig.decl.args.length+j
    ∃ pos bytes tail, readDeclaration (emitter.place src) (text.toList.drop pos) = some (bytes,tail) ∧
      (m.regions[b.region]?).map (fun region => region.data.toList) = some bytes ∧
      runOp policy (entrySlots orig args) m (.byteLoad dst src arg .u8) =
        .ok (loadResult bytes.toArray i.toNat dst (entrySlots orig args) m) := by
  obtain ⟨pos,tail,read⟩ := (init frame chosen at_ literal).read plain
  refine ⟨pos,_,tail,read,?_,?_⟩
  · rw [link.region ⟨_,member,slot,List.mem_of_getElem? at_,literal⟩ mem]
    rfl
  · rw [←arity]
    exact link.load_arg mem member at_ literal args index

end ViveProofs.Compiler.ByteLiterals.Native
