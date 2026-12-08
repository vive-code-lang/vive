-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Physical.Results
import Vive.Compiler.Optimization.Flow
import Vive.Core.Reference.Refusal
import Vive.Core.SSA.Correctness

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

open Reference
def exitOf (ok : Bool) : Exit := if ok then .success else .refusal
@[simp] theorem pass (ok : Bool) : (exitOf ok == .success) = ok := by cases ok <;> rfl
@[simp] theorem entered (ok : Bool) : (exitOf ok == .preflight) = false := by cases ok <;> rfl

def relevant : Operation α β → Bool
  | .set .. | .countZeros .. | .scalar _ (.wordOfOctet _) | .bin .. | .divmod .. | .select ..
  | .byteLoad .. | .octetLoad .. | .cmp .. | .move .. | .scalar _ (.copy _) => true
  | .scalar _ (.integer f _ _) => f.transfersToWord true
  | _ => false

theorem lowering {site : Site} (src : site.instruction = .step op y n) : site.lower = .step (lowers site op) y n := by simp [Site.lower,src,lowers]
theorem lowered {site : Site} (src : site.instruction = .step op y n) (frame : site.lower = .step raw i j) : lowers site op = raw :=
  (IR.Instruction.step.inj ((lowering src).symm.trans frame)).1

private theorem remains (h : relevant op) : relevant (lowers site op) := by
  unfold relevant at h
  split at h <;> first | contradiction | exact h

open Vive.Compiler.Optimization.Flow (survives keeps scheduled)

def held (plan : CallFrame.Plan) (i : Nat) (ok : Bool) (op : Op) :=
  let known := survives (Thunk.pure plan) op ok i
  match op with
  | .call .. | .protocol .. | .bank .. | .choice | .joinStart => known
  | .hash .. | .hashRef .. | .equal .. | .compareKeys .. | .relateRefs .. => true
  | _ => !ok || known

private theorem primitive_held (raw : runOp policy s m op = .ok out) (h : held plan i out.ok op) :
    out.slots[i]? = s[i]? := by
  unfold held at h
  dsimp only at h
  split at h <;> first | contradiction | exact keeps raw h | skip
  rcases Bool.or_eq_true_iff.mp h with no | k
  · rw [runOp_refused raw (by simpa using no)]
  · exact keeps raw k

theorem scheduled_held (event : Provider.Observed q op s ok t) (h : held plan i ok op) : t[i]? = s[i]? := by
  exact scheduled (plan := Thunk.pure plan) event (by cases event <;> exact h)

def preserves (plan : CallFrame.Plan) (site : Site) (exit : Exit) (i : Nat) : Bool :=
  if exit == .preflight then true else
    match site.lower with
    | .step op .. => held plan i (exit == .success) op
    | _ => true

structure Transfer (plan : CallFrame.Plan) (site : Site) (exit : Exit) (s t : Slots) : Prop where
  retained : ∀ i, preserves plan site exit i → t[i]? = s[i]?
  primitive : ∀ op y n, site.instruction = .step op y n → relevant op →
    ∃ policy m out, runOp policy s m (lowers site op) = .ok out ∧ out.ok = (exit == .success) ∧ t = out.slots

/-- A provider history overapproximates the outcome of every protocol step. -/
def extra : Vive.Core.Instr → List (Nat × Exit)
  | .step (.protocol _) y n => if y = n then [] else [(n,.refusal)]
  | _ => []

def successors (ins : Vive.Core.Instr) := SSA.successors ins ++ extra ins

def Step (plan : CallFrame.Plan) (p : CheckedProc) (pc : Nat) (s : Slots) (dst : Nat) (t : Slots) : Prop :=
  ∃ site exit, p.graph.sites[pc]? = some site ∧ (dst,exit) ∈ successors site.lower ∧ Transfer plan site exit s t

private theorem toSite {p : CheckedProc} {pc : Nat} (hit : p.code[pc]? = some raw) :
    ∃ site, p.graph.sites[pc]? = some site ∧ site.lower = raw := by
  rw [SSA.fetch] at hit
  exact Option.map_eq_some.mp hit

theorem edges {op : Op} (reached : ok = true ∨ op.canTakeFailure) :
    ((if ok then y else n),exitOf ok) ∈ successors (.step op y n) := by
  apply List.mem_append_left
  have found : ((if ok then y else n),exitOf ok) ∈ Instr.edges (.step op y n) .success (fun _ b => exitOf b) := by
    cases ok <;> simp [Instr.edges] at *; simp [reached]
  unfold SSA.successors
  split <;> first | exact List.mem_append_left _ found | exact found

theorem jump {p : CheckedProc} {pc : Nat} (hit : p.code[pc]? = some (.jump dst)) : Step plan p pc s dst s := by
  obtain ⟨site,here,frame⟩ := toSite hit
  refine ⟨site,.success,here,by simp [frame,successors,SSA.successors,Instr.edges],fun _ _ => rfl,?_⟩
  intro op y n h
  have := lowering h
  rw [frame] at this
  cases this

theorem actual {p : CheckedProc} {pc : Nat} (hit : p.code[pc]? = some (.step op y n)) (raw : runOp policy s m op = .ok out) :
    Step plan p pc s (if out.ok then y else n) out.slots := by
  obtain ⟨site,here,frame⟩ := toSite hit
  refine ⟨site,exitOf out.ok,here,by rw [frame]; exact edges (runOp_outcome raw),?_,?_⟩
  · intro i k
    simp [preserves,frame] at k
    exact primitive_held raw k
  · intro op i j src _
    rw [lowered src frame]
    exact ⟨_,_,_,raw,(pass _).symm,rfl⟩

theorem Transfer.other {site : Site} {s t : Slots} (frame : site.lower = .step op y n) (opaque_ : ¬relevant op)
    (kept : ∀ i, preserves plan site exit i → t[i]? = s[i]?) : Transfer plan site exit s t :=
  ⟨kept, fun _ _ _ h ok => (opaque_ ((lowered h frame) ▸ remains ok)).elim⟩

theorem refused {p : CheckedProc} {pc : Nat} (hit : p.code[pc]? = some (.step (.call name ts args (w :: ws)) y n)) :
    Step plan p pc s n s := by
  obtain ⟨site,here,frame⟩ := toSite hit
  refine ⟨site,.preflight,here,by simp [frame,successors,SSA.successors],Transfer.other frame (by simp [relevant]) (fun _ _ => rfl)⟩

theorem outside {s t : Slots} {p : CheckedProc} {pc : Nat} (hit : p.code[pc]? = some (.step op y n))
    (allow : ((if ok then y else n),exitOf ok) ∈ successors (.step op y n)) (excluded : ¬relevant op)
    (same : ∀ i, held plan i ok op → t[i]? = s[i]?) : Step plan p pc s (if ok then y else n) t := by
  obtain ⟨site,here,frame⟩ := toSite hit
  exact ⟨site,exitOf ok,here,by rw [frame]; exact allow,Transfer.other frame excluded (by simpa [preserves,frame] using same)⟩

end ViveProofs.Optimization.WordFacts.Physical
