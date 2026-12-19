-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Commands
import Vive.Compiler.Correspondence.Framed.Programs
import Vive.Compiler.Correspondence.Framed.EditCall.Roles

/-! Bind the independently read commands as a typed script. Table qualification
    may rename the offset and payload workers. All other traversal components
    survive this binding in order. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface.Frame (CountLoop)
open Core (Result)

private def Program.loans (p : Program) (script : Frame.Script) : Result (List Frame.ReadUse) := do
  let workers := p.workerProjections.toList.filterMap fun w =>
    (script.labels.val.lookup w.input.ready).bind (w.input.openedLoan? script)
  let mut live := workers ++ (← outstanding script p.calls)
  for w in p.editors ++ p.pairs.map (·.call) do
    let entry ← w.opening script
    for f in entry.projections do
      if f.kind = .loan then live := ⟨f.src,f.dst,f.first,entry.key⟩ :: live
  return live

/-- Core resolves the primitive operands, indexed fields, call grants
    and frame layouts of the interpreted actions in the ordinary way. -/
def Program.script (p : Program) (s : Frame.Source) (input : Core.Checked) (name origin : String)
    (scope : Frame.LinkedScope input := ⟨_,rfl⟩) : Result Frame.Script := do
  let s := {s with signature := p.origin.signature s.signature}
  let counts ← s.resolveCounts (p.ranges.map RangeSite.count)
  let locals := p.locals.map fun (n, ty) => n ++ ":" ++ ty
  let locals := p.discardedWord?.elim locals fun dst => locals.push (dst ++ ":word")
  let script ← Frame.scriptFrom s input name origin locals (p.lines origin)
    {calculations := p.calculations,reads := p.reads,predicates := p.predicates,counts} {} scope
  let children := (s.slice?.bind (·.original?)).elim [] (fun d => (Core.ExclusiveSlices.children d).map (·.name))
  return {script with loans := ← p.loans script, children}

def shapeOf (l : CountLoop) : CountLoop := {l with tables := none}

private theorem preservedList (select : α → β) (f : α → Result α)
    (kept : ∀ a b, f a = .ok b → select b = select a) (xs : List α)
    (h : xs.mapM f = .ok ys) : ys.map select = xs.map select := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨a, step, more⟩ := Result.bind_ok h
    obtain ⟨tail, rest, eq⟩ := Result.bind_ok more
    cases eq
    simp [kept _ _ step, ih rest]

private theorem preserved (select : α → β) {f : α → Result α} {xs ys : Array α}
    (h : xs.mapM f = .ok ys) (kept : ∀ a b, f a = .ok b → select b = select a) :
    ys.toList.map select = xs.toList.map select := by
  rw [Array.mapM_eq_mapM_toList] at h
  cases run : xs.toList.mapM f with
  | error e => rw [run] at h; contradiction
  | ok values =>
    rw [run] at h
    cases h
    exact preservedList select f kept _ run

theorem qualified_ranges {s : Frame.Source} (h : s.resolveCounts raw = .ok loops) :
    loops.toList.map shapeOf = raw.toList.map shapeOf := by
  unfold Frame.Source.resolveCounts at h
  apply preserved shapeOf h
  intro r s ran
  dsimp only at ran
  split at ran
  · obtain ⟨_, _, next⟩ := Result.bind_ok ran
    obtain ⟨_, _, eq⟩ := Result.bind_ok next
    cases eq
    rfl
  · cases ran
    rfl

variable {name origin : String} {script : Frame.Script} {i : Nat} {site : RangeSite}

theorem scriptFrom_ranges
    (h : Frame.scriptFrom src input name origin locals lines observed guards scope = .ok script) :
    script.counts = observed.counts.toList := by
  unfold Frame.scriptFrom Frame.scriptOf at h
  cases eq : src.slice? <;> simp only [eq] at h
  all_goals repeat' first | (cases h; rfl) | obtain ⟨_, _, h⟩ := Result.bind_ok h | split at h | contradiction

theorem Program.ranges_kept (p : Program) (h : p.script s input name origin = .ok script) :
    script.counts.map shapeOf = p.ranges.toList.map (shapeOf ∘ RangeSite.count) := by
  unfold Program.script at h
  obtain ⟨qs, normalize, next⟩ := Result.bind_ok h
  obtain ⟨before,ready,next⟩ := Result.bind_ok next
  obtain ⟨_,_,done⟩ := Result.bind_ok next
  cases done
  change before.counts.map _ = _
  rw [scriptFrom_ranges ready, qualified_ranges normalize, Array.toList_map, List.map_map]

theorem Program.range_at (p : Program) (h : p.script s input name origin = .ok script)
    (source : p.ranges[i]? = some site) :
    ∃ loop, script.counts[i]? = some loop ∧ shapeOf loop = shapeOf site.count := by
  have entry := congrArg (fun xs : List CountLoop => xs[i]?) (p.ranges_kept h)
  simp only [List.getElem?_map, Array.getElem?_toList, source, Option.map_some, Function.comp_apply] at entry
  cases live : script.counts[i]? with
  | none => simp [live] at entry
  | some loop => exact ⟨loop, rfl, by simpa [live] using entry⟩

end Vive.Compiler.Correspondence.Framed
