-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Expansion.Eval

/-! Amortize activation and eligibility checks against the source-row prices of the selected call tree. -/
namespace ViveProofs.Cost.Expansion

open Vive
open Vive.Source (Declaration Line)
open Vive.Surface.Export (Names)
open Vive.Surface.Export.Inlining
open Worklist (weight)

open Inlining (charge descendants Chosen)

structure Prices (ctx : Context) (pool : List String) (frames lines : String→Nat) : Prop where
  nested : ∀ {n d}, Chosen ctx n d → n ∈ pool
  frames : ∀ {n d}, n ∈ pool → ctx.declarations[n]? = some d →
    1 + weight (descendants ctx frames) (Export.calls d.body.toList) ≤ frames n
  lines : ∀ {n d}, n ∈ pool → ctx.declarations[n]? = some d →
    d.body.size + weight (descendants ctx lines) (Export.calls d.body.toList) ≤ lines n

variable {ctx : Context} {pool : List String} {frames lines : String→Nat}

def price (ctx : Context) (table : String→Nat) := charge (descendants ctx table)

theorem called {d : Declaration} (use_ : prepare ctx f ln s = .ok (some (d,c)) t) :
    ∃ n, Export.direct ln.words = [n] ∧ Chosen ctx n d := by
  obtain ⟨n,id_,link,_⟩ := Inlining.prepared use_ ""
  exact ⟨n,id_,link⟩

theorem direct_price (eq : Export.direct ln.words = [n]) (pick : Chosen ctx n d) (cost : String→Nat) :
    price ctx cost ln = cost n := by
  simp [price,charge,eq,descendants,Std.HashSet.mem_iff_contains.mp pick.1]

theorem offered_eq (eq : Export.direct ln.words = [n]) (pick : Chosen ctx n d) : offered ctx ln = d.body.size := by
  unfold offered
  change price ctx _ ln = _
  rw [direct_price eq pick]
  simp [pick.2]

theorem Prices.offer (budget : Prices ctx pool frames lines) (ln : Line) : offered ctx ln ≤ price ctx lines ln := by
  unfold offered price charge
  apply Inlining.smaller
  intro x _
  unfold descendants
  by_cases active : ctx.selected.contains x
  · simp only [active,if_true]
    cases q : ctx.declarations[x]? with
    | none => simp
    | some d =>
      change d.body.size ≤ lines x
      have used := budget.lines (budget.nested ⟨Std.HashSet.mem_iff_contains.mpr active,q⟩) q
      omega
  simp [active]

theorem Prices.child {child : Declaration} (budget : Prices ctx pool frames lines) (root : p ∈ pool) (read_ : ctx.declarations[p]? = some d)
    (ref_ : x ∈ Export.calls d.body.toList) (chosen : Chosen ctx x child) : frames x < frames p := by
  have upper := budget.frames root read_
  have le_ := Inlining.member_le (descendants ctx frames) ref_
  have eq : descendants ctx frames x = frames x := if_pos (Std.HashSet.mem_iff_contains.mp chosen.1)
  rw [eq] at le_
  omega

structure Paid (w : Work) (d : Declaration) (f l : Nat) : Prop where
  depth : w.depth ≤ w.frames
  count : w.frames ≤ f
  queries : w.prepared ≤ w.inputs
  size : w.inputs ≤ l
  screened : w.screened + d.body.size ≤ l

structure Partial (ctx : Context) (frames lines : String→Nat) (ls : List Line) (w : Work) : Prop where
  depth : w.depth ≤ w.frames
  count : w.frames ≤ weight (price ctx frames) ls
  queries : w.prepared ≤ ls.length + w.inputs
  size : w.inputs ≤ weight (price ctx lines) ls
  screened : w.screened ≤ weight (price ctx lines) ls

theorem Partial.zero (ls : List Line) : Partial ctx frames lines ls {} :=
  ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

theorem Partial.line (tail : Partial ctx frames lines ls w) (budget : Prices ctx pool frames lines) (ln : Line) :
    Partial ctx frames lines (ln::ls) (Work.query ctx ln w) := by
  obtain ⟨_,_,_,_,_⟩ := tail
  have cost := budget.offer ln
  constructor <;> simp only [Work.query,Worklist.weight_cons,List.length_cons] <;> omega

theorem Partial.join (tail : Partial ctx frames lines ls w) (dep : Paid q d (frames n) (lines n))
    (use_ : Export.direct ln.words = [n]) (pick : Chosen ctx n d) :
    Partial ctx frames lines (ln::ls) (Work.query ctx ln (q.join w)) := by
  obtain ⟨_,_,_,_,_⟩ := tail
  obtain ⟨_,_,_,_,_⟩ := dep
  constructor <;> simp only [Work.query,Work.join,Worklist.weight_cons,List.length_cons,direct_price use_ pick,offered_eq use_ pick] <;> omega

theorem stop (dep : Paid q d (frames n) (lines n)) (use_ : Export.direct ln.words = [n]) (pick : Chosen ctx n d) :
    Partial ctx frames lines (ln::ls) (Work.query ctx ln q) := by
  have cost := (Partial.zero ls).join dep use_ pick
  simpa [Work.join] using cost

def visits (ctx : Context) (counts : String→Nat) (d : Declaration) := weight (descendants ctx counts) (Export.calls d.body.toList)

theorem Partial.all (h : Partial ctx frames lines ls w) (sub : ls.Sublist d.body.toList) :
    Paid (Work.frame d w) d (1 + visits ctx frames d) (d.body.size + visits ctx lines d) := by
  have up (x : String→Nat) : weight (price ctx x) ls ≤ visits ctx x d := by
    rw [price,visits,←Inlining.charges]; exact Inlining.weighted sub
  have count := up frames
  have inputs := up lines
  have size : ls.length ≤ d.body.size := by simpa using sub.length_le
  obtain ⟨_,_,_,_,_⟩ := h
  constructor <;> simp only [Work.frame] <;> omega

theorem Paid.le (h : Paid w d f l) (a : f ≤ x) (b : l ≤ y) : Paid w d x y :=
  ⟨h.depth,Nat.le_trans h.count a,h.queries,Nat.le_trans h.size b,Nat.le_trans h.screened b⟩

end ViveProofs.Cost.Expansion
