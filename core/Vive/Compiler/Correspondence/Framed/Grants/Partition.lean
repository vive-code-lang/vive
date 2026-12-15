-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Programs
import Vive.Surface.Frame.CallScope.Siblings
import Vive.Core.Reference.WindowSeparation

/-! Recover the parent and both saved coordinates of a loan from its
    issued operands. Sibling frames transfer input i to output i. -/
namespace Vive.Compiler.Correspondence.Framed.Grants.Partition

abbrev Cut := String × String
abbrev SourceCut := String × Option Cut
abbrev Stage := List (String × SourceCut)

private def operand (word : String) : Option SourceCut :=
  match Surface.Frame.windowParts? word with
  | none => some (word,none)
  | some (src,[a,n]) => some (src,some (a,n))
  | _ => none

private def step : Command → Option Stage
  | .effect "call" (_ :: args) _ => do
    let size := args.length / 2
    guard (size * 2 == args.length)
    return (args.drop size).zip (← (args.take size).mapM operand)
  | .effect op [dst,src,a,n] _ =>
    if op == "view.open" || op == "bytes.window" || op == "slice.open" || op == "span.open" then
      some [(dst,src,some (a,n))] else none
  | _ => none

def stages (first : Nat) (commands : Array (Surface.Site × Command)) : Option (List Stage) :=
  let added := commands.extract first commands.size
  added.toList.reverse.mapM (fun (_,c) => step c)

/-- A subrange counts from the original base only through whole or
    prefix parents. Relaying a whole descriptor preserves its cut. -/
def origin : List Stage → String → Option SourceCut
  | [], dst => some (dst,none)
  | row :: rest, dst => match row.lookup dst with
    | none => origin rest dst
    | some (src,none) => origin rest src
    | some (src,some cut) => match origin rest src with
      | none => none
      | some (root,prior) =>
        if prior.all (·.1 == "0") then some (root,some cut) else none

abbrev FrameSlots := List (Source.Formal × String)
abbrev Windows := Nat → Source.Formal → Option Surface.Frame.Sibling.Window

def requested (direct : Bool) (window? : Windows) (x : (Source.Formal × String) × Nat) (dst : String) : SourceCut :=
  -- An unchanged call operand carries its cut into the callee’s preflight.
  let ((f,src),i) := x
  (src, if direct && dst == src then none else (window? i f).map fun w => (w.start,w.count))

abbrev Exact (slots : FrameSlots) (window? : Windows) (direct : Bool) (steps : List Stage) (issued : Array String) :=
  issued.size = slots.length ∧ ∀ x ∈ slots.zipIdx,
    origin steps issued[x.2]! = some (requested direct window? x issued[x.2]!)

def check (slots : FrameSlots) (window? : Windows) (direct : Bool) (issue : Read (Array String)) :
    Read (Array String) := fun ctx before => do
  let first := before.program.commands.size
  let (places,after) ← (issue.run ctx).run before
  let some steps := stages first after.program.commands | throw "unrecognized window grant"
  unless Exact slots window? direct steps places do throw "different issued window"
  return (places,after)

theorem checked (h : ((check slots window? direct action).run ctx).run before = .ok (places,after)) :
    ∃ steps, stages before.program.commands.size after.program.commands = some steps ∧
      Exact slots window? direct steps places := by
  obtain ⟨⟨ps,done⟩,_,last⟩ := Core.Result.bind_ok h
  dsimp only at last
  split at last
  · rename_i steps found
    split at last
    · rename_i shape
      cases last
      exact ⟨steps,found,shape⟩
    · contradiction
  · contradiction

open Core.Reference
variable {view : String → ByteView} {win : Cut → Core.CallWindow} {s : Slots}

def Arrives (s : Slots) (view : String → ByteView) (win : Cut → Core.CallWindow) (row : Stage) :=
  ∀ dst src span, row.lookup dst = some (src,span) → Portion s (view src) (view dst) (span.map win)

/-- Given the saved coordinates and each successful transfer, the
    final descriptor is the exact authored cut of the original parent. -/
theorem delivered (zero : ∀ n, (win ("0",n)).start = .lit 0)
    (passed : ∀ row ∈ steps, Arrives s view win row) (h : origin steps dst = some (src,span)) :
    Portion s (view src) (view dst) (span.map win) := by
  induction steps generalizing dst src span with
  | nil => cases h; rfl
  | cons row rest ih =>
    obtain ⟨this,earlier⟩ := List.forall_mem_cons.mp passed
    unfold origin at h
    split at h
    · exact ih earlier h
    · rename_i parent slot
      rw [show view dst = view parent from this _ _ _ slot]
      exact ih earlier h
    · rename_i parent cut slot
      have taken : WindowSlice s (win cut) (view parent) (view dst) := this _ _ _ slot
      split at h
      · contradiction
      · rename_i root prior seen
        split at h
        · rename_i prefix_
          cases h
          have received := ih earlier seen
          cases prior with
          | none => rw [show view parent = view src from received] at taken; exact taken
          | some extent =>
            obtain ⟨start,n⟩ := extent
            have same : start = "0" := by simpa using prefix_
            subst start
            exact taken.enlarge (WindowSlice.prefix received (zero _))
        · contradiction

end Vive.Compiler.Correspondence.Framed.Grants.Partition
