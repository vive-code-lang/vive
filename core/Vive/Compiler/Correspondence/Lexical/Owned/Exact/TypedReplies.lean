-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Replay

/-!
# Typed roles of the actual supplied replies

A reply in a physical invocation tree comes from the returned
frame of a called worker or the typed reply of a native leaf.
Every demanded transition in its lexical projection has a full
typed input, and its public reply projects values satisfying the
deployed parameter types and exit grants.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact

open Core Reference Marked
open FrameOccupancy.Composition (Inputs)

def delivered (prog : Program) (g : Checked) : Supply σ := fun name args _ _ ok out _ _ =>
  ∃ q raw, g.findProc? name = some q ∧ Inputs g.records q.decl args ∧
    Typed.Parameters g.records q.decl (q.decl.liveOnExit ok) raw ∧ prog.publicSlots name raw = out

variable {g : Checked} {ctx : Session g σ} {prog : Program}

theorem Running.denied (past : Running ctx q args pc s m h prior) (fetch : q.code[pc]? = some (.step (.call name ts xs ws) y z))
    (prep : prepareCall s xs ws = .ok none) : Running ctx q args z s m h prior := by
  obtain ⟨count,⟨_,_,seg⟩,ks,seen⟩ := past
  exact ⟨count,⟨_,_,seg.denied fetch prep⟩,ks,seen.next (.ordinary (by
    simp [Machine.advance,fetch,prep,bind,Except.bind,pure,Except.pure]))⟩

private theorem noRequest (h : e ∈ effects q op s result) : ∀ name, e.name ≠ .procedure name := by
  rcases List.mem_append.mp h with rel | obs
  · cases d : releaseAt q op <;> simp [releases,d] at rel
    cases rel
    simp [Exchange.release]
  rcases interaction_kind obs with eq | it
  · rw [eq]; simp
  unfold items at it
  split at it
  · cases List.mem_singleton.mp it
    simp [Exchange.item]
  · contradiction

private theorem primitives (es : List Exchange) (free : ∀ e ∈ es, ∀ name, e.name ≠ .procedure name)
    (met : ∀ req, Meets supplied ((prog.visibleTree tree).demands req)) :
    ∀ req, Meets supplied ((prog.visibleTree (Tree.primitives es mem host tree)).demands req) := by
  induction es with
  | nil => exact met
  | cons e es ih =>
    obtain ⟨top,rest⟩ := List.forall_mem_cons.mp free
    intro req
    change Meets supplied ((prog.visibleTree (Tree.primitive e mem host (Tree.primitives es mem host tree))).demands req)
    rw [Program.visible_primitive]
    cases t : e.name <;> simp [t] at top
    all_goals simpa [Tree.primitive,Tree.demands,project,t] using (ih rest {req with before := mem, state := host})

theorem Details.delivered {seen : Observes g ctx.policy ctx.oracle q pc s m h trace point n k}
    (info : Details seen tree) (done : point = .returned ok out) (past : Running ctx q args pc s m h prior) :
    Typed.Parameters g.records q.decl (q.decl.liveOnExit ok) out ∧
      ∀ req, Meets (Exact.delivered prog g) ((prog.visibleTree tree).demands req) := by
  induction info generalizing ok out args prior with
  | ret fetch =>
    cases done
    exact ⟨past.reached.result fetch,fun _ => meets_nil⟩
  | jump fetch _ ih => exact ih done (past.jump fetch)
  | denied fetch pre _ ih => exact ih done (past.denied fetch pre)
  | op fetch ran _ ih =>
    obtain ⟨result,met⟩ := ih done (past.step fetch ran)
    exact ⟨result,primitives _ (fun _ h => noRequest h) met⟩
  | call fetch prep found local_ body _ sub tail =>
    obtain ⟨typed,inside⟩ := sub rfl (past.child fetch prep found local_)
    obtain ⟨result,later⟩ := tail done (past.call fetch prep found local_ body.observation)
    refine ⟨result,fun req => ?_⟩
    rw [Program.visible_call]
    apply meets_append.mpr
    refine ⟨?_,later _⟩
    simp only [answer,Program.nested]
    split
    · exact inside _
    · apply meets_cons.mpr
      exact ⟨_,_,by simpa using Provider.resolved found,past.reached.arguments fetch prep found,typed,rfl⟩
  | native fetch prep found leaf reply _ ih =>
    obtain ⟨result,later⟩ := ih done (past.native fetch prep found leaf reply)
    have inputs := past.reached.arguments fetch prep found
    have typed := (ctx.supplier _ _ _ found leaf _ _ _ _ _ reply inputs).2
    refine ⟨result,fun req => ?_⟩
    rw [Program.visible_call,Program.nested_external]
    apply meets_append.mpr
    exact ⟨meets_cons.mpr ⟨_,_,by simpa using Provider.resolved found,inputs,typed,rfl⟩,later _⟩

theorem EmitsTree.delivered (run : EmitsTree prog ctx.root g ctx.policy ctx.oracle ctx.proc ctx.args ctx.mem ctx.host ok out n k tree) :
    Meets (Exact.delivered prog g) (tree.demands ⟨ctx.root,ctx.args,ctx.mem,ctx.host,ok,out,n,k⟩) := by
  obtain ⟨_,_,⟨_,_,info⟩,_,rfl⟩ := run
  exact (info.delivered rfl (Running.root ctx)).2 _

theorem Family.typedTree (f : Family prog g) (ctx : Session g σ) (own : (prog.definition ctx.root).isSome)
    (run : EmitsTree prog ctx.root g ctx.policy ctx.oracle ctx.proc ctx.args ctx.mem ctx.host ok out n k tree) :
    ProducesTree prog (delivered prog g) ctx.root ctx.args ctx.mem ctx.host ok out n k tree :=
  ((f.tree_iff ctx own).mpr run).replay_iff.mpr run.delivered

theorem Family.typedReplies (f : Family prog g) (ctx : Session g σ) (own : (prog.definition ctx.root).isSome)
    (run : Emits prog ctx.root g ctx.policy ctx.oracle ctx.proc ctx.args ctx.mem ctx.host ok out n k) :
    Produces prog (delivered prog g) ctx.root ctx.args ctx.mem ctx.host ok out n k := by
  obtain ⟨_,tree⟩ := emits_recorded.mpr run
  exact produces_recorded.mp ⟨_,f.typedTree ctx own tree⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
