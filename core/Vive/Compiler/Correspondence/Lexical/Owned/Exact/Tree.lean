-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Language

/-!
# Ordered public invocation trees

A response includes its request, answer, intermediate memory and
provider state. A retained helper contributes its own tree. An
opaque supplier contributes its public response at the call site.
The projection trims private reply slots at every depth.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

inductive Tree (σ : Type) where
  | external
  | done
  | response (reply : Exchange) (body : Tree σ) (mem : Memory) (state : σ) (later : Tree σ)

namespace Tree

def primitive (reply : Exchange) (m : Memory) (s : σ) (tail : Tree σ) := response reply external m s tail

def primitives (calls : List Exchange) (m : Memory) (h : σ) (tail : Tree σ) :=
  calls.foldr (fun reply tree => primitive reply m h tree) tail

def replies : Tree σ → List Exchange
  | .response r _ _ _ next => r :: next.replies
  | _ => []

@[simp] theorem primitives_nil (tree : Tree σ) : primitives [] m h tree = tree := rfl

@[simp] theorem primitives_one (tree : Tree σ) : primitives [r] m h tree = primitive r m h tree := rfl

theorem replies_primitives (calls : List Exchange) (next : Tree σ) : (primitives calls m h next).replies = calls ++ next.replies := by
  induction calls with
  | nil => rfl
  | cons a _ ih => exact congrArg (List.cons a) ih

end Tree

def Program.owned (p : Program) : Target → Bool
  | .procedure n => (p.definition n).isSome
  | _ => false

def Program.visibleTree (p : Program) : Tree σ → Tree σ
  | .response reply child m h tail =>
    let nested := if p.owned reply.name then p.visibleTree child else .external
    .response (project (responses p.contracts) reply) nested m h (p.visibleTree tail)
  | .external => .external
  | .done => .done

def Program.nested (p : Program) (name : String) (tree : Tree σ) :=
  if (p.definition name).isSome then p.visibleTree tree else .external

@[simp] theorem Program.nested_external (p : Program) : p.nested name (Tree.external : Tree σ) = .external := by
  simp [nested,visibleTree]

@[simp] theorem Program.visible_done (p : Program) : p.visibleTree (Tree.done : Tree σ) = .done := rfl

@[simp] theorem Program.visible_call (p : Program) (tree : Tree σ) :
    p.visibleTree (.response (answer name args b out) body m state tree) =
      .response (answer name args b (p.publicSlots name out)) (p.nested name body) m state (p.visibleTree tree) := rfl

@[simp] theorem Program.visible_primitive (p : Program) (tree : Tree σ) :
    p.visibleTree (.primitive r m state tree) = .primitive (project (responses p.contracts) r) m state (p.visibleTree tree) := by
  simp [visibleTree,Tree.primitive]

@[simp] theorem project_release : project (responses sigs) (.release v) = .release v := rfl
@[simp] theorem project_text : project (responses sigs) (.textEq x y b) = .textEq x y b := rfl
@[simp] theorem project_item : project (responses sigs) (.item i x y s out) = .item i x y s out := by
  have eq : (entire 2).project #[out.slots[x]!,out.slots[y]!] = #[out.slots[x]!,out.slots[y]!] := entire_project _
  simp [project,Exchange.item,responses,eq]

theorem Program.visibleReplies (p : Program) (tree : Tree σ) : (p.visibleTree tree).replies = p.history tree.replies := by
  induction tree with
  | external | done => rfl
  | response r _ _ _ _ _ more => exact congrArg (List.cons _) more

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
