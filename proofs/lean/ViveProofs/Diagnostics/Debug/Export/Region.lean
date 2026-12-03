-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ParallelReturn
import Vive.Core.Instantiation.ReachProof

/-! A private parallel call cannot become reachable without its owning gate. -/
namespace ViveProofs.Diagnostics.Debug
open Vive.Core

namespace Region

private def forbidden (site : Parallel.Site) (pair : Instr × Nat) :=
  pair.2 != site.gate && pair.2 != site.leftPC && (pair.1.mapEdges () (fun _ _ => ())).any (fun edge => site.inside edge.1)

private def inspect (site : Parallel.Site) (pair : Instr × Nat) (_ : Unit) : Result (ForInStep Unit) :=
  if forbidden site pair then throw "parallel worker call has an outside predecessor" else pure (.yield ())

private theorem inspected (xs : List (Instr × Nat)) (ok : forIn xs () (inspect site) = .ok final) :
    ∀ x ∈ xs, ¬forbidden site x := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.forIn_cons,inspect] at ok
    split at ok <;> try contradiction
    exact List.forall_mem_cons.mpr ⟨by assumption,ih ok⟩

def Closed (q : CheckedProc) (site : Parallel.Site) :=
  ¬site.inside 0 ∧ ∀ x ∈ q.code.toList.zipIdx, ¬forbidden site x

private theorem empty {a b c : Nat} (no : ¬[a,b,c].contains 0) : ¬(0 == a || 0 == b || 0 == c) := by
  simp [or_assoc] at no ⊢
  omega

theorem closed (admitted : Parallel.site q pc = .ok s) : Closed q s := by
  unfold Parallel.site at admitted
  split at admitted <;> try contradiction
  obtain ⟨⟨left,lt,xs,ry,rn⟩,_,a⟩ := Result.bind_ok admitted
  obtain ⟨⟨right,ts,ys,both,l⟩,_,b⟩ := Result.bind_ok a
  obtain ⟨⟨again,us,zs,r,n⟩,_,ok⟩ := Result.bind_ok b
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i noentry
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i _ scan
  cases ok
  refine ⟨?_,inspected _ scan⟩
  exact empty noentry

private theorem edge {ins : Instr} (next : dst ∈ ins.successors) : (dst,()) ∈ ins.mapEdges () (fun _ _ => ()) := by
  cases ins <;> simp [Instr.successors,Instr.edges,Instr.mapEdges] at *
  · exact next.imp_right And.right
  · assumption

theorem Closed.incoming {pc : Nat} (c : Closed q s) (into : s.inside dst) (from_ : q.code[pc]? = some ins)
    (next : (dst,()) ∈ ins.mapEdges () (fun _ _ => ())) : pc = s.gate ∨ pc = s.leftPC := by
  have pair : (q.code.toList.zipIdx)[pc]? = some (ins,pc) := by simp [List.getElem?_zipIdx,from_]
  have allowed := c.2 _ (List.mem_of_getElem? pair)
  have enters : (ins.mapEdges () (fun _ _ => ())).any (fun edge => s.inside edge.1) :=
    List.any_eq_true.mpr ⟨(dst,()),next,into⟩
  by_cases gate : pc = s.gate
  · exact .inl gate
  right
  simpa [forbidden,gate,enters] using allowed

/-- Every reachable private arm PC was entered from its own gate.
    Consequently the gate itself is in the retained stream. -/
theorem Closed.gate (c : Closed q s) (live : ProcFlow.Visited q.code pc) (inside : s.inside pc) :
    ProcFlow.Visited q.code s.gate := by
  induction live with
  | entry => exact (c.1 inside).elim
  | edge prior found next ih =>
    rcases c.incoming inside found (edge next) with same|same
    · rwa [same] at prior
    · exact ih (by simp [Parallel.Site.inside,same])


open Reference.ParallelReturn (site_calls)

private theorem leftGate (a : Parallel.site q s.gate = .ok s) (b : Parallel.site q t.gate = .ok t)
    (overlap : t.inside s.leftPC) : s.gate = t.gate := by
  have enter := (site_calls _ _ _ a).2.1
  rcases (closed b).incoming overlap enter (by simp [Instr.mapEdges]) with same|bad
  · exact same
  obtain ⟨_,call⟩ := (site_calls _ _ _ b).2.2.1
  rw [bad,call] at enter
  cases Option.some.inj enter

private theorem rightGate (a : Parallel.site q s.gate = .ok s) (b : Parallel.site q t.gate = .ok t)
    (right : pc = s.rightYes ∨ pc = s.rightNo) (overlap : t.inside pc) : s.gate = t.gate := by
  obtain ⟨_,from_⟩ := (site_calls _ _ _ a).2.2.1
  rcases (closed b).incoming overlap from_ (by simpa [Instr.mapEdges] using right) with bad|same
  · rw [bad,(site_calls _ _ _ b).2.1] at from_
    cases Option.some.inj from_
  exact leftGate a b (by simp [Parallel.Site.inside,same])

/-- Private calls of different accepted launches are disjoint. -/
theorem unique (a : Parallel.site q s.gate = .ok s) (b : Parallel.site q t.gate = .ok t)
    (hs : s.inside pc) (ht : t.inside pc) : s = t := by
  have eq : s.gate = t.gate := by
    simp only [Parallel.Site.inside,Bool.or_eq_true,beq_iff_eq,or_assoc] at hs
    rcases hs with rfl|right
    · exact leftGate a b ht
    · exact rightGate a b right ht
  rw [eq,b] at a
  exact Except.ok.inj a.symm

end Region

end ViveProofs.Diagnostics.Debug
