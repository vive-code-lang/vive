-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing
import ViveProofs.Cost.Precision

/-! The context reader processes the tail before the head, propagates
    the first failure, and calls the sparse solver for each concrete
    body. On success its tables become the frames in the certificate.
    These counts cover context inference for the supplied plan. -/
namespace ViveProofs.Cost.Contexts

open Vive.Core Vive.Core.Typing
open Propagation (answer)
open Worklist (weight)

structure Call where
  proc : CheckedProc
  batches : List (Vive.Analysis.Propagation.Work Point)

def sites (calls : List Call) := weight (fun c => Propagation.sites c.batches) calls

private def rules (p : Checked) (plan : CallFrame.Plan) (q : CheckedProc) := Flow.rules (env p q.decl plan)

def demands (p : Checked) (plan : CallFrame.Plan) (calls : List Call) :=
  weight (fun c => Propagation.generated (rules p plan c.proc) c.proc.code c.batches) calls

def limit (qs : List CheckedProc) :=
  weight (fun q => if body q then Typing.budgetFor q.code.size q.decl.slots else 0) qs

def edgeLimit (p : Checked) (plan : CallFrame.Plan) (qs : List CheckedProc) :=
  weight (fun q => if body q then
    Typing.precision q.decl.slots * Typing.edgeCount (env p q.decl plan) q.code else 0) qs

private abbrev Batches (p : Checked) (plan : CallFrame.Plan) (q : CheckedProc) :=
  Propagation.Trace (rules p plan q) q.code (Propagation.first (rules p plan q) q.code)

/-- A call is recorded at the head after the tail returns. The
    records are thus in declaration order, and their reverse gives
    the order of the solver invocations. -/
inductive Read (p : Checked) (plan : CallFrame.Plan) :
    List CheckedProc → List Call → Except Failure Frames → Prop where
  | finish : Read p plan [] [] (.ok {})
  | failure (tail : Read p plan qs cs (.error why)) : Read p plan (q :: qs) cs (.error why)
  | skip (tail : Read p plan qs cs (.ok fs)) (external : body q = false) :
      Read p plan (q :: qs) cs (.ok fs)
  | invoke (tail : Read p plan qs cs (.ok fs)) (concrete : body q)
      (trace : Batches p plan q batches out) :
      Read p plan (q :: qs) (⟨q,batches⟩ :: cs) (out.map (fs.insert q.decl.name))

variable {p : Checked} {plan : CallFrame.Plan} {result : Except Failure Frames}

theorem read (p : Checked) (plan : CallFrame.Plan) (qs : List CheckedProc) :
    ∃ calls, Read p plan qs calls (answer (contexts p plan qs)) := by
  induction qs with
  | nil => exact ⟨[],.finish⟩
  | cons q qs ih =>
    obtain ⟨cs,done⟩ := ih
    have get : environments p plan = ⟨_,rfl⟩ := Subtype.ext (environments p plan).property
    simp only [contexts,get] at done ⊢
    rw [contexts.go]
    cases row : contexts.go p plan ⟨_,rfl⟩ qs with
    | failed why _ =>
      rw [row] at done
      exact ⟨cs,.failure done⟩
    | found fs _ =>
      rw [row] at done
      by_cases use : body q
      · simp only [use,dite_true]
        obtain ⟨ws,trace⟩ := Propagation.infer_trace (rules p plan q) q.code
        change Batches p plan q ws (answer (Flow.infer (env p q.decl plan) q.code)) at trace
        cases local_ : Flow.infer (env p q.decl plan) q.code <;>
          rw [local_] at trace <;> exact ⟨_,.invoke done use trace⟩
      · simp only [use,Bool.false_eq_true,dite_false]
        exact ⟨cs,.skip done (Bool.eq_false_iff.mpr use)⟩

theorem Read.unique (run : Read p plan qs cs result) (other : Read p plan qs ds out) :
    cs = ds ∧ result = out := by
  induction run generalizing ds out with
  | finish => cases other; exact ⟨rfl,rfl⟩
  | failure _ ih =>
    cases other with
    | failure tail => exact ih tail
    | skip tail _ | invoke tail _ _ => cases (ih tail).2
  | skip _ no ih =>
    cases other with
    | failure tail => cases (ih tail).2
    | skip tail _ => exact ih tail
    | invoke _ yes _ => simp [no] at yes
  | invoke _ yes trace ih =>
    cases other with
    | failure tail => cases (ih tail).2
    | skip _ no => simp [no] at yes
    | invoke tail _ passes =>
      obtain ⟨rfl,eq⟩ := ih tail
      cases Except.ok.inj eq
      obtain ⟨rfl,rfl⟩ := trace.unique passes
      exact ⟨rfl,rfl⟩

theorem read_iff (p : Checked) (plan : CallFrame.Plan) (qs : List CheckedProc) (out : Except Failure Frames) :
    answer (contexts p plan qs) = out ↔ ∃ calls, Read p plan qs calls out := by
  obtain ⟨cs,h⟩ := read p plan qs
  exact ⟨fun eq => ⟨cs,eq ▸ h⟩,fun ⟨_,k⟩ => (h.unique k).2⟩

theorem Read.complete (run : Read p plan qs cs result) (ok : result.isOk) :
    cs.map (·.proc) = qs.filter body := by
  induction run with
  | finish => rfl
  | failure => contradiction
  | skip _ no ih => simp [no,ih ok]
  | invoke _ yes _ ih => simp [yes,ih rfl]

private theorem local_bound (ran : Batches p plan q ws out) :
    Propagation.Bounded (rules p plan q) q.code ws (Typing.budgetFor q.code.size q.decl.slots) 3 := by
  simpa [rules,env] using Typing.refined ran

/-- Early failure may skip other procedures. Each actual call consumes
    at most its own site's budget regardless of recursion between bodies. -/
theorem Read.cost (run : Read p plan qs cs result) :
    sites cs ≤ limit qs ∧ demands p plan cs ≤ limit qs * 3 := by
  induction run with
  | finish => simp [sites,demands,limit]
  | failure _ ih => simp only [limit,Worklist.weight_cons] at ih ⊢; omega
  | skip _ no ih => simpa [limit,no] using ih
  | invoke _ yes trace ih =>
    have bound := local_bound trace
    have preds := bound.visits
    have succs := bound.edges
    simp only [sites,demands,limit,Worklist.weight_cons,yes,if_true] at ih ⊢
    omega

/-- The sharper bound charges each body for its potential outgoing
    edges, with multiplicity if two outcomes target the same site. -/
theorem Read.edges (run : Read p plan qs cs result) : demands p plan cs ≤ edgeLimit p plan qs := by
  induction run with
  | finish => simp [demands,edgeLimit]
  | failure _ ih => simp only [edgeLimit,Worklist.weight_cons] at ih ⊢; omega
  | skip _ no ih => simpa [edgeLimit,no] using ih
  | invoke _ yes trace ih =>
    have local_ := Typing.edges trace
    simpa [demands,edgeLimit,yes,rules,env] using Nat.add_le_add local_ ih

def instructions (qs : List CheckedProc) := weight (fun q => q.code.size) qs

/-- `s` bounds the number of slots in a declaration. The extra one
    per procedure accounts for a request for PC 0 when the body is empty. -/
theorem limit_le (qs : List CheckedProc) (s : Nat) (width : ∀ q ∈ qs, q.decl.slots.length ≤ s) :
    limit qs ≤ qs.length + instructions qs * Typing.height s := by
  induction qs with
  | nil => simp [limit,instructions]
  | cons q qs ih =>
    obtain ⟨w,rest⟩ := List.forall_mem_cons.mp width
    have h : Typing.height q.decl.slots.length ≤ Typing.height s :=
      Nat.add_le_add_right (Nat.mul_le_mul w (Nat.add_le_add_right w 2)) 2
    have scale := Nat.mul_le_mul_left q.code.size (Nat.le_trans (Typing.precision_le q.decl.slots) h)
    specialize ih rest
    simp only [limit,instructions,Worklist.weight_cons,List.length_cons,Nat.add_mul] at ih ⊢
    split <;> simp only [Typing.budgetFor] at ih ⊢ <;> omega

/-- The measured context reader returns the frame tables stored in a
    successful typing certificate. It invokes inference exactly once
    for each procedure with a body, and makes at most `limit` site
    queries and `3*limit` demands over the whole program. -/
theorem certified (ok : certifyWith p root plan = .ok c) :
    ∃ calls, Read p plan p.procs calls (.ok c.val.frames) ∧
      calls.map (·.proc) = p.procs.filter body ∧
      sites calls ≤ limit p.procs ∧ demands p plan calls ≤ limit p.procs * 3 := by
  obtain ⟨cs,ran⟩ := read p plan p.procs
  have actual := (certifyWith_sound ok).contexts
  cases h : contexts p plan p.procs with
  | failed _ bad => exact (bad _ actual).elim
  | found m derivation =>
    have eq := derivation.unique actual
    rw [h] at ran
    subst m
    exact ⟨cs,ran,ran.complete rfl,ran.cost⟩

end ViveProofs.Cost.Contexts
