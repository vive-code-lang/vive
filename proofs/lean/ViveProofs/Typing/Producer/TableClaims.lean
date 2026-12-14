-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.FramePlan
import ViveProofs.Typing.Producer.TableTypes

/-! Admission and the published preservation solver inspect the
    same argument occurrences and writes to each demanded formal.
    Their claims agree at every request used by the vacancy analysis. -/
namespace ViveProofs.Typing.Producer.Tables
open Vive.Core Vive.Core.Admission Vive.Core.Typing
variable {o : Origin}

private theorem edges (ok : o.Produces src concrete exclude p) (req : CallFrame.Requested p k)
    (found : p.findProc? k.1 = some q) (issued : o.Frame q b) :
    CallFrame.edges b.code plan k.2 = CallFrame.edges q.code plan k.2 := by
  funext ⟨pc,side⟩
  obtain ⟨r,typed,hit⟩ := issued.typed_reads pc
  cases input : b.code[pc]? <;> simp only [input,Option.map_none,Option.map_some] at hit
  · simp [CallFrame.edges,CallFrame.advance,input,hit]
  rename_i ins
  cases ins <;> simp only [CallFrame.edges,CallFrame.advance,CallFrame.outcomes,CallFrame.carries,input,hit,Option.map,ReadMap.instruction]
  have known := produced_operator (plan:=plan) ok (findDecl?_member found).1 hit
  have index := requested_type (plan:=plan) ok req found
  rw [refusal_eq,Allocation.canTakeFailure_eq,keeps index typed known,keeps index typed known]

theorem checks (ok : o.Produces src concrete exclude p) (req : CallFrame.Requested p (CallFrame.formal k))
    (found : p.findProc? k.1 = some q) (issued : o.Frame q b) :
    CallFrame.checks (fun _ => some b.code) plan k = CallFrame.checks (fun _ => some q.code) plan k := by
  have same : CallFrame.intact b.code k.2.2 = CallFrame.intact q.code k.2.2 := by
    funext pt
    obtain ⟨r,_,hit⟩ := issued.typed_reads pt.1
    unfold CallFrame.intact
    rw [hit]
    cases b.code[pt.1]? <;> try rfl
    rename_i ins; cases ins <;> rfl
  have next := edges (plan:=plan) ok req found issued
  simp only [CallFrame.formal] at next
  exact CallFrame.checks_congr rfl rfl next same

theorem includes (ok : o.Produces src concrete exclude p) (unique : (p.procs.map (·.decl.name)).Nodup) :
    Supply.Includes (o.batch.plan b).contains (CallFrame.infer p).contains := by
  have carry : o.PreservesPlan p (o.batch.plan b) := by
    intro key member _ found _ issued valid
    rw [←checks ok (reached_keys ok unique b key member) found issued]
    exact valid
  exact fun _ hit => Std.HashSet.mem_iff_contains.mp (emitted_keys ok unique carry (Std.HashSet.mem_iff_contains.mpr hit))

/-- At a demanded call site, acceptance of a claim in the final
    graph agrees exactly with the decision made during admission. -/
theorem agreement (ok : o.Produces src concrete exclude p) (unique : (p.procs.map (·.decl.name)).Nodup)
    (decl : signature ∈ o.source.procs) (resolved : resolveBody o.source o.scope o.raw.methods signature = .ok b)
    (ask : CallFrame.formal k ∈ (o.candidate b).needs) :
    (o.batch.plan (o.candidate b)).contains k = (CallFrame.infer p).contains k := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨includes ok unique _,fun hit => ok.promise unique decl resolved ask (CallFrame.inferred_valid p) hit ?_⟩
  intro key mem _ found _ frame passed
  have req := (CallFrame.infer_full.mp (Std.HashSet.mem_toList.mp mem)).1
  rw [checks ok req found frame]
  exact passed

def Agrees (code : Array Instr) (a b : CallFrame.Plan) :=
  ∀ k, CallFrame.formal k ∈ CallFrame.demands code → a.contains k = b.contains k

theorem Agrees.trans (l : Agrees code a b) (r : Agrees code b c) : Agrees code a c :=
  fun k mem => (l k mem).trans (r k mem)

theorem agreed (ok : o.Produces src concrete exclude p) (unique : (p.procs.map (·.decl.name)).Nodup)
    (decl : signature ∈ o.source.procs) (resolved : resolveBody o.source o.scope o.raw.methods signature = .ok b)
    (frame : o.Frame q (o.candidate b)) (sparse : Sparse q.decl) :
    Agrees q.code (o.batch.plan (o.candidate b)) (CallFrame.infer p) := by
  intro k mem
  exact agreement ok unique decl resolved (needed frame sparse mem)

end ViveProofs.Typing.Producer.Tables
