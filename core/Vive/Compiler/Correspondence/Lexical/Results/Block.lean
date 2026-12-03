-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Results.Flow
import Vive.Compiler.Correspondence.Lexical.Layout

/-! Check lexical statements against one declared result shape.
    The proof follows the source structure and is uniform in the
    activation's arguments and number of loop iterations. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Results
open Core (Result)

def block (r : Replies) (d : Shape) (ctx : Context) : (b : Block) → Result (PLift (Valid r d ctx b.run))
  | .labels .. => .error "expected a lexical value body"
  | .done => .ok ⟨Valid.nop⟩
  | .transfer s again => .ok ⟨Valid.transfer s again⟩
  | .declare n ty v tail => do
    let rhs ← expression r d ctx v
    let b ← block r d ((.named n.text,.shape ty)::ctx) tail
    return ⟨(rhs.declare (name := n.text) (ty := ty)).andThen (b.down.map Flow.pop (fun _ => Fits.pop))⟩
  | .assign n ty v tail => do
    let rhs ← expression r d ctx v
    let b ← block r d ctx tail
    if ok : (ctx.kind (.named n.text)).acceptsType ty then return ⟨(rhs.assign ok).andThen b.down⟩
    throw s!"assignment changes the declared type of '{n.text}'"
  | .effect _ v tail => do
    let rhs ← expression r d ctx v
    let b ← block r d ctx tail
    return ⟨rhs.effect.andThen b.down⟩
  | .branch _ test yes no tail => do
    let c ← expression r d ctx test
    let y ← block r d ctx yes
    let n ← block r d ctx no
    let b ← block r d ctx tail
    return ⟨(Valid.select c y.down n.down).andThen b.down⟩
  | .inspect _ v arms bs tail => do
    let arg ← expression r d ctx v
    let ps ← verifyAll (fun i => block r d (locals arms ctx arg.range i) (bs i)) (List.finRange arms.size)
    let b ← block r d ctx tail
    have all : ∀ i, Valid r d (locals arms ctx arg.range i) (bs i).run := fun i => ps.down i (List.mem_ofFn.mpr ⟨i,rfl⟩)
    return ⟨(Valid.branches arg all).andThen b.down⟩
  | .loop _ test body tail => do
    let c ← expression r d ctx test
    let a ← block r d ctx body
    let b ← block r d ctx tail
    return ⟨(Valid.loop c a.down).andThen b.down⟩
  | .count name _ limit body tail => do
    let bound ← expression r d ctx limit
    let local_ := Context.count name.text ctx
    let test ← expression r d local_ Count.condition
    let inc ← expression r d local_ Count.increment
    let a ← block r d local_ body
    let b ← block r d ctx tail
    return ⟨Valid.count (name := name.text) bound test inc a.down b.down⟩
  | .ret _ none => .ok ⟨Valid.refuse⟩
  | .ret site (some v) => do
    let e ← expression r d ctx v
    if fit : e.range.within d then return ⟨e.returns fit⟩
    throw s!"{site.line}:{site.column}: unproved return domain"

def TypedBody (r : Replies) (p : Procedure) := Valid r p.result (Context.params p.params) p.body.run

def procedure (r : Replies) (p : Procedure) : Result (PLift (TypedBody r p)) :=
  block r p.result (Context.params p.params) p.body

theorem TypedBody.yields {p : Procedure} (h : TypedBody r p) (valid : Accepted r log)
    (run : p.yields args log value) : (Range.shape p.result).accepts value := by
  have input : Hoare r (fun _ => True) (Fits p.result (Context.params p.params)) (.pure (arguments p)) := by
    apply Hoare.pure
    intro xs _
    unfold arguments
    split
    · trivial
    · exact Ready.params (by assumption)
  exact (input.andThen h).get trivial run valid

end Results

end Vive.Compiler.Correspondence.Lexical
