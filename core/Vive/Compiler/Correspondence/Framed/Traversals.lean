-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Flow
import Vive.Compiler.Correspondence.Framed.RangeTransport
import Vive.Compiler.Correspondence.Iteration.Reader

namespace Vive.Compiler.Correspondence.Framed
open Core (Checked CheckedProc Result)

abbrev Body (s : Frame.Source) (ctx : Selection.Context) (graph : Checked) (q : CheckedProc) :=
  Frame.Expansion (script s ctx.linked q.decl.name q.decl.origin) ctx graph q

/-- The expected operations come from the entire retained token stream,
    including each statement delimiter. Structured control and lexical
    operands are interpreted before the Core operand resolver runs. -/
theorem Body.source {s : Frame.Source} {ctx : Selection.Context} {q : CheckedProc}
    (body : Body s ctx graph q) :
    ∃ rows flow p, (∃ start : Mark "{", ∃ stop : Mark "}", ∃ eof : Mark "<eof>",
      s.body.tokens.toList = start.val :: spell rows ++ [stop.val, eof.val]) ∧
      shape rows = .ok flow ∧ meaning s q.decl.origin flow = .ok p ∧
      p.script s ctx.linked q.decl.name q.decl.origin = .ok body.script := by
  obtain ⟨flow, p, read, plan, _, done⟩ := script_read body.parsed
  unfold readFlow at read
  split at read
  · rename_i rows scanned
    exact ⟨rows, flow, p, block_tokens scanned, read, plan, done⟩
  · contradiction

namespace Body
variable {s : Frame.Source} {ctx : Selection.Context} {graph : Checked} {q : CheckedProc}

/-- A traversal in this body has a lexical parse and a checked typed
    site at the same ordinal. Qualification resolves its table names. -/
def Origin (b : Body s ctx graph q) (p : Program) (i : Nat) (header : Phrase) : Prop :=
  ∃ site loop, p.ranges[i]? = some site ∧ site.header = header ∧
    rangeHead site.parser header = .ok (loop.binder, site.source) ∧
    shapeOf loop = shapeOf site.count ∧ b.script.counts[i]? = some loop ∧
    Iteration.CheckedRange (Frame.Expansion.source b) q.decl.slots.length loop

/-- Select the enclosing lexical scope by its sequence of direct child
    ordinals. Every written traversal in that scope has a checked site. -/
def Traversals (b : Body s ctx graph q) : Prop :=
  ∃ outer p scope, readFlow s = .ok outer ∧ meaning s q.decl.origin outer = .ok p ∧
    p.script s ctx.linked q.decl.name q.decl.origin = .ok b.script ∧ scopeAt outer p.scopePath = some scope ∧
    (p.origin.headers scope).size = b.script.counts.length ∧
    ∀ i header, (p.origin.headers scope)[i]? = some header → Origin b p i header

theorem traversals (b : Body s ctx graph q) (checked : Iteration.CheckedBody b n) : Traversals b := by
  obtain ⟨flow, p, lexical, plan, covered, made⟩ := script_read b.parsed
  obtain ⟨scope, nested, ordered, _⟩ := covered.atScope
  refine ⟨flow, p, scope, lexical, plan, made, nested, ?_, ?_⟩
  · have eq := congrArg List.length (p.ranges_kept made)
    simpa [ordered] using eq.symm
  · intro i header at_
    rw [ordered, Array.getElem?_map] at at_
    cases got : p.ranges[i]? with
    | none => simp [got] at at_
    | some site =>
      rw [got] at at_
      have token : site.header = header := Option.some.inj at_
      obtain ⟨loop, found, shape⟩ := p.range_at made got
      have same := congrArg Surface.Frame.CountLoop.binder shape
      change loop.binder = site.count.binder at same
      exact ⟨site, loop, got, token, by rw [same, ← token]; exact site.parses, shape, found,
        checked.2 loop (List.mem_of_getElem? found)⟩

end Body
end Vive.Compiler.Correspondence.Framed
