-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths.Direct

/-!
# Reading a raw Reference observation

Each raw local reply contributes its public projection to the
source history. Returning and pending instructions use the same
prefix argument. The endpoint retains its exact memory and host
state, including when no supplier reply is available.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
open Core Reference Marked

variable {g : Checked} {ctx : Session g σ} {p : Program}

private def view (p : Program) (name : String) (args : Slots) (prior : List Exchange) (m : Memory) (h : σ) : Focus σ :=
  ⟨name,args,p.history prior,m,h⟩

private theorem call (family : Family p g) (member : Member p g name q) (past : Running ctx q args pc s m h prior)
    (fetch : q.code[pc]? = some (.step (.call target ts xs ws) y z)) (prep : prepareCall s xs ws = .ok (some (actual,parents)))
    (reply : Response ctx target actual m h ok raw mid u tree)
    (later : Reads p (p.environment ctx) (view p name args (prior ++ [answer target actual ok raw]) mid u)
      (p.history calls) point n k) :
    Reads p (p.environment ctx) (view p name args prior m h) (p.history (answer target actual ok raw :: calls)) point n k := by
  obtain ⟨_,found⟩ := Response.find reply
  have issued := member.invoked family.aligned past fetch prep found
  refine .reply (.call issued (received family past fetch prep reply)) ?_
  simpa [view,Focus.received] using later

private theorem inspect (family : Family p g) (seen : Observes g ctx.policy ctx.oracle q pc s m h trace point n k)
    (member : Member p g name q) (past : Running ctx q args pc s m h prior) :
    Reads p (p.environment ctx) (view p name args prior m h) (p.history trace) (exposePoint p name point) n k := by
  induction seen generalizing name args prior with
  | ret fetch => exact .now (member.finished family.aligned past fetch)
  | request fetch pre =>
    cases member.instruction fetch with
    | call found => exact .now (member.invoked family.aligned past fetch pre found)
    | primitive ok => simp [ordinary,Typed.direct] at ok
  | text fetch => exact .now (member.compared family.aligned past fetch)
  | item fetch => exact .now (member.replaced family.aligned past fetch)
  | release fetch mark live =>
    rw [FrameOccupancy.Composition.source_slot live]
    exact .now (member.dropped family.aligned past fetch mark live)
  | jump fetch _ ih => exact ih member (past.jump fetch)
  | denied fetch pre _ _ =>
    cases member.instruction fetch with
    | primitive ok => simp [ordinary,Typed.direct] at ok
    | call _ => cases pre
  | op fetch ran _ ih =>
    have later := ih member (past.step fetch ran)
    cases member.instruction fetch with
    | call _ => contradiction
    | item diff =>
      obtain ⟨effect,same⟩ := Exchange.replace_of_run diff ran
      simp only [effects,interactions,items,releases,releaseAt,Option.map_none,Option.toList_none,List.nil_append,
        List.singleton_append,Program.history,List.map_cons,project_item]
      refine .reply (.item (member.replaced family.aligned past fetch) effect) ?_
      simpa [view,Focus.received,effects,interactions,items,releases,releaseAt,same,Program.history] using later
    | text =>
      obtain ⟨bit,_,same⟩ := comparedText ran
      refine .reply (.text (member.compared family.aligned past fetch) bit) ?_
      simpa [view,Focus.received,effects,interactions,releases,releaseAt,same] using later
    | primitive ok =>
      cases changed (primitive ok) past.reached.inert ran with
      | silent _ no eq => simpa [no,eq] using later
      | release mark live events mem =>
        rw [events]
        refine .reply (.release (member.dropped family.aligned past fetch mark live)) ?_
        simpa [view,Focus.received,events,mem] using later
      | text => simp [ordinary,isText] at ok
  | call fetch prep found local_ body _ _ ih =>
    obtain ⟨_,info⟩ := recorded body
    exact call family member past fetch prep (.worker found local_ ⟨_,_,info⟩)
      (ih member (past.call fetch prep found local_ body))
  | native fetch prep found leaf reply _ ih =>
    exact call family member past fetch prep (.native found leaf reply) (ih member (past.native fetch prep found leaf reply))

theorem Observed.source (family : Family p g) (run : Observed p ctx a calls point n k) (active : Active p ctx a) :
    Reads p (p.environment ctx) (a.expose p) calls point n k := by
  obtain ⟨_,_,seen,rfl,rfl⟩ := run
  obtain ⟨mem⟩ := active.checked
  exact inspect family seen mem active.running

theorem observation_iff (family : Family p g) (active : Active p ctx a) :
    Reads p (p.environment ctx) (a.expose p) calls point n k ↔ Observed p ctx a calls point n k :=
  ⟨fun path => path.target family active rfl,fun path => path.source family active⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
