-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Transport.Checked
import Vive.Core.Parallel.Grants

/-! Follow the complete physical binding at the issued call PC.
    The selector words remain in source order. Branch labels are
    symbolic through argument preparation and optional cleanup. -/
namespace ViveProofs.CoreSyntax.Policy.Transport
open Vive.Core
open Vive.Source (Invocation)
open Check (Continuation)
open Diagnostics.Sites (Path)
open Vive.Core.Parallel.Grant (requested)

variable {o : Admission.Origin} {s : Diagnostics.Sites.Path o}

private theorem restore {x y : Line} (eq : metadata x = metadata y) (kind : x.content = c) :
    x = {y with content := c} := by
  rw [←kind]
  exact congrArg (fun l : Line => {l with content := x.content}) eq

theorem Route.payload (r : Route s q i ln) :
    ∃ operands cleanup, let v := Transport.sent r.invocation operands cleanup
      r.row = Refusal.rewrite {ln with content := .invoke v} ∧ r.edge = v.edge := by
  obtain ⟨row,index,note,inv,ops,clear,src,call_,edge⟩ := r.plan.written
  have eq := Option.some.inj (Except.ok.inj (src.symm.trans r.read))
  subst inv
  have written := restore note call_
  have key := r.site.resolved.1
  have actual : s.resolver.decl.body[r.preparedPC]? = some (Refusal.rewrite row) := (Refusal.expanded _).original index
  exact ⟨ops,clear,by rw [Option.some.inj (key.symm.trans actual),written],edge⟩

/-- A continuation with a concrete final label that is distinct
    from the single-token refusal suffix. -/
def NamedExit : Continuation → Prop
  | .target last | .otherwise last | .branch _ last => last ≠ "?"
  | _ => False

theorem NamedExit.sent {inv : Invocation} (safe : NamedExit inv.edge) (args) (cleanup) : NamedExit (Transport.sent inv args cleanup).edge := by
  obtain ⟨_,_,edge⟩ := inv
  cases cleanup <;> cases edge <;> exact safe

theorem NamedExit.stable {inv : Invocation} (safe : NamedExit inv.edge) (src : Line) :
    Refusal.rewrite {src with content := .invoke inv} = {src with content := .invoke inv} := by
  have suffix : ¬Check.refusalRequest {src with content := .invoke inv} := by
    obtain ⟨name,binding,edge⟩ := inv
    cases edge <;> try contradiction
    all_goals
      change ¬((("call" :: name :: binding.words) ++ _).getLast? == some "?")
      rw [List.getLast?_append]
      simpa [Continuation.words,NamedExit] using safe
  rw [Refusal.rewrite,if_neg suffix]

theorem Route.carried (r : Route s q i ln) (safe : NamedExit r.invocation.edge) :
    ∃ operands cleanup, let v := Transport.sent r.invocation operands cleanup
      q.decl.body[r.pc]? = some {ln with content := .invoke v} ∧ r.edge = v.edge := by
  obtain ⟨args,cleanup,eq,edge⟩ := r.payload
  rw [(safe.sent _ _).stable] at eq
  exact ⟨args,cleanup,r.output.1.trans (congrArg some eq),edge⟩

theorem Route.claims (r : Route s q i ln) (safe : NamedExit r.invocation.edge) :
    requested q r.pc = r.invocation.binding.grants := by
  obtain ⟨args,cleanup,idx,_⟩ := r.carried safe
  rw [requested,idx]
  rfl

theorem Route.request (r : Route s q i ln) (call_ : ln.content = .invoke inv) : r.invocation = inv := by
  have eq := r.read
  rw [call_] at eq
  exact (Option.some.inj (Except.ok.inj eq)).symm

theorem Published.worker {pc : Nat} (p : Published o g d) (site : d.body[pc]? = some ln)
    (call_ : ln.content = .invoke inv) (edge : NamedExit inv.edge) :
    ∃ r : Route p.path p.proc pc ln, r.invocation = inv ∧ requested p.proc r.pc = inv.binding.grants := by
  obtain ⟨r⟩ := p.route site (.call call_)
  have read := r.request call_
  refine ⟨r,read,?_⟩
  rw [←read] at edge ⊢
  exact r.claims edge

end ViveProofs.CoreSyntax.Policy.Transport
