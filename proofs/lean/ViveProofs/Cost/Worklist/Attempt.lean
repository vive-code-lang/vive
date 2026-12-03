-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Worklist

/-! Observations through the first refusal, including the refusing
    transfer. Treat failures as sinks for a comparison scan. The real
    traversal inspects a prefix of its ordered vertices and incurs at
    most its probe, transfer and pending-space costs. -/
namespace ViveProofs.Cost.Worklist

open Vive.Analysis.Reachable

variable {α : Type} [BEq α]

def Work.le (a b : Work) := a.probes ≤ b.probes ∧ a.transfers ≤ b.transfers ∧ a.peak ≤ b.peak

inductive Attempt (next : α → Except String (List α)) :
    List α → List α → List α → Except String (List α) → Work → Prop
| finish : Attempt next [] seen seen.reverse (.ok seen.reverse) ⟨0,0,0⟩
| stop (fresh : seen.contains x = false) (why : next x = .error e) :
    Attempt next (x::pending) seen (x::seen).reverse (.error e) ⟨1,1,pending.length+1⟩
| skip (seen_ : seen.contains x = true) (rest : Attempt next pending seen order result w) :
    Attempt next (x::pending) seen order result ⟨w.probes+1,w.transfers,max (pending.length+1) w.peak⟩
| step (fresh : seen.contains x = false) (body : next x = .ok children)
    (rest : Attempt next (children ++ pending) (x :: seen) order result w) :
    Attempt next (x::pending) seen order result ⟨w.probes+1,w.transfers+1,max (pending.length+1) w.peak⟩

variable {next : α → Except String (List α)}

def Evidence (next : α → Except String (List α)) (pending seen tried : List α) (w : Work) : Except String (List α) → Prop
| .ok xs => tried = xs ∧ ∃ run : Scan next pending seen xs, Counted run w
| .error e => ∃ culprit, Refusal next pending seen tried culprit e

theorem Attempt.evidence (h : Attempt next pending seen tried out w) : Evidence next pending seen tried w out := by
  induction h with
  | finish => exact ⟨rfl,.finish,.finish⟩
  | stop fresh why => exact ⟨_,.stop fresh why⟩
  | @skip pending seen tried result w x known _ ih =>
    cases result with
    | ok => obtain ⟨eq,scan,paid⟩ := ih; exact ⟨eq,.skip known scan,.skip (known := known) paid⟩
    | error => obtain ⟨_,fail⟩ := ih; exact ⟨_,.skip known fail⟩
  | @step x children pending seen tried result w fresh body _ ih =>
    cases result with
    | ok => obtain ⟨eq,scan,paid⟩ := ih; exact ⟨eq,.visit fresh body scan,.visit (fresh := fresh) (called := body) paid⟩
    | error => obtain ⟨_,fail⟩ := ih; exact ⟨_,.visit fresh body fail⟩

theorem Attempt.expansions (h : Attempt next pending seen tried out w) :
    w.transfers + seen.length = tried.length ∧ w.transfers ≤ w.probes := by
  induction h <;> simp_all <;> omega

theorem Attempt.first (t : Attempt next roots [] order (.error msg) w) :
    ∃ prior culprit, order = prior ++ [culprit] ∧
      (∀ i ∈ prior, ∃ cs, next i = .ok cs) ∧ next culprit = .error msg := by
  obtain ⟨x,failed⟩ := t.evidence
  obtain ⟨prior,eq,success,why⟩ := failed.first (by simp)
  exact ⟨prior,x,eq,success,why⟩

theorem Attempt.unique (a : Attempt next pending seen order out w) (b : Attempt next pending seen ys result z) :
    order = ys ∧ out = result ∧ w = z := by
  induction a generalizing ys result z with
  | finish => cases b; simp
  | stop f h => cases b <;> simp_all
  | skip k _ ih =>
    cases b with
    | stop f _ | step f _ _ => rw [k] at f; contradiction
    | skip _ t => obtain ⟨rfl,rfl,rfl⟩ := ih t; simp
  | step fresh body _ ih =>
    cases b with
    | stop _ err => rw [body] at err; contradiction
    | skip known _ => rw [fresh] at known; contradiction
    | step _ called t =>
      cases Except.ok.inj (body.symm.trans called)
      obtain ⟨rfl,rfl,rfl⟩ := ih t
      simp

private theorem prefix_of {run : Scan (withSinks next) pending seen found} (paid : Counted run w) :
    ∃ tried out u, Attempt next pending seen tried out u ∧ tried <+: found ∧ Work.le u w := by
  induction paid with
  | finish => exact ⟨_,_,_,.finish,⟨[],by simp⟩,by simp [Work.le]⟩
  | @skip pending seen found w x known _ _ ih =>
    obtain ⟨order,out,u,attempt,pre,le⟩ := ih
    exact ⟨order,out,_,.skip known attempt,pre,by unfold Work.le at *; dsimp; omega⟩
  | @visit children pending x seen found w fresh called tail _ ih =>
    cases got : next x with
    | error msg => exact ⟨_,_,_,.stop fresh got,tail.precedes,by unfold Work.le; dsimp; omega⟩
    | ok cs =>
      have eq : cs = children := by simpa [withSinks,got,Except.toOption] using called
      subst cs
      obtain ⟨order,out,u,attempt,pre,le⟩ := ih
      exact ⟨order,out,_,.step fresh got attempt,pre,by unfold Work.le at *; dsimp; omega⟩

variable [Hashable α] [LawfulBEq α]

theorem Attempt.result (h : Attempt next roots [] tried out w) : reachableFromRoots roots next = out := by
  have ev := h.evidence
  cases out with
  | ok => obtain ⟨_,scan,_⟩ := ev; exact result_of_scan scan
  | error => obtain ⟨_,fail⟩ := ev; exact result_of_refusal fail

/-- The comparison graph continues after each refused transfer. Its
    work bounds also apply to the real reader, which stops at the first. -/
theorem attempted {ok : reachableFromRoots roots (withSinks next) = .ok found}
    (count : Counted (reachableFromRoots_scan ok) w) :
    ∃ tried u, Attempt next roots [] tried (reachableFromRoots roots next) u ∧ tried <+: found ∧ Work.le u w := by
  obtain ⟨xs,result,u,run,pre,le⟩ := prefix_of count
  rw [run.result]
  exact ⟨xs,u,run,pre,le⟩

theorem finite_attempt (allowed : List α) (seed : roots ⊆ allowed)
    (closed : ∀ i ∈ allowed, ∀ cs, next i = .ok cs → cs ⊆ allowed) :
    ∃ order w, Attempt next roots [] order (reachableFromRoots roots next) w := by
  obtain ⟨_,ok⟩ := sinks allowed seed closed
  obtain ⟨_,count⟩ := counted (reachableFromRoots_scan ok)
  obtain ⟨tried,u,tr,_⟩ := attempted (ok := ok) count
  exact ⟨tried,u,tr⟩

end ViveProofs.Cost.Worklist
