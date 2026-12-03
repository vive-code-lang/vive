-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Persistence.Result
import ViveProofs.Effects.Generation.Prepared
import ViveProofs.Effects.Pipeline

/-! Every emitted monomorphic function is represented by the
    ordered names and types of its parameters and its result in
    the assembled signature table. The shared solver records
    the same typed slots for all rows under a given key. -/

namespace ViveProofs.Inference.Persistence

open Vive.Surface Vive.Surface.Elaboration
open Unification

theorem Parameters.unique (a : Parameters s ps xs) (b : Parameters s ps ys) : xs = ys := by
  induction a generalizing ys with
  | nil => cases b; rfl
  | cons got _ ih =>
    cases b with
    | cons also rest =>
      cases Option.some.inj (got.symm.trans also)
      rw [ih rest]

theorem Recorded.same (a : Recorded q f) (b : Recorded q g) (eq : f.decl.name.text = g.decl.name.text) :
    f.params = g.params ∧ f.result = g.result := by
  have sig : header q f = header q g := by unfold header; rw [eq]
  exact ⟨Array.toList_inj.mp (a.params.unique (sig.symm ▸ b.params)),Option.some.inj (a.result.symm.trans (sig.symm ▸ b.result))⟩

def MatchesRow (f : CheckedFunction) (sig : FunctionType) := sig.params = f.params ∧ sig.result = f.result

def Listed (env : TypeEnv) (f : CheckedFunction) :=
  ∃ sig, env.signatures[f.decl.name.text]? = some sig ∧ MatchesRow f sig

private theorem installs (val : f.decl.value = .function fn) : Listed (installSignature env f) f := by
  unfold Listed installSignature
  simp [val,MatchesRow]

private theorem retains (present : Listed env f) (a : Recorded q f) (b : Recorded q g) : Listed (installSignature env g) f := by
  unfold installSignature
  split
  · rename_i fn hit
    by_cases eq : f.decl.name.text = g.decl.name.text
    · obtain ⟨params,result⟩ := b.same a eq.symm
      simp [Listed,MatchesRow,eq,params,result]
    · simpa [Listed,Std.HashMap.getElem?_insert,Ne.symm eq] using present
  · exact present

private theorem fold (all : AllRecorded q fs) (a : Recorded q f) (val : f.decl.value = .function fn)
    (start : Listed env f ∨ f ∈ fs) : Listed (fs.foldl installSignature env) f := by
  induction fs generalizing env with
  | nil => exact start.resolve_right (by simp)
  | cons x xs ih =>
    apply ih (fun g mem => all g (.tail _ mem))
    rcases start with here|mem
    · exact .inl (retains here a (all x (.head _)))
    · rcases List.mem_cons.mp mem with rfl|next
      · exact .inl (installs val)
      · exact .inr next

theorem checkPrepared_listed (ok : checkPrepared units env ext pub = .ok out) (mem : f ∈ out.functions)
    (val : f.decl.value = .function fn) : Listed out.types f := by
  obtain ⟨_,_,_,_,_,_,_,_,records,_⟩ := prepared_rows ok
  rw [(Effects.Generation.check_prepared ok).2]
  change Listed (out.functions.foldl installSignature env) f
  rw [←Array.foldl_toList]
  have seen := Array.mem_toList.mpr mem
  exact fold records (records _ seen) val (.inr seen)

theorem admitted_listed (h : Effects.Admits units ext pub out) (mem : f ∈ out.functions)
    (val : f.decl.value = .function fn) : Listed out.types f := by
  obtain ⟨env,raw,_,prep,effects_,_,same⟩ := h
  obtain ⟨g,hit,views⟩ := ((Effects.admitted_bodies effects_).trans same.bodies).symm.member mem
  have decl := (Effects.body_fields views).1
  obtain ⟨sig,known_,m⟩ := checkPrepared_listed prep hit (decl.symm ▸ val)
  rw [decl] at known_
  have eqv : MatchesRow (Effects.bodyView g) sig := m
  rw [views] at eqv
  unfold Listed
  rw [←same.signatures,Effects.signatures effects_,known_]
  refine ⟨_,rfl,?_⟩
  unfold Effects.updated
  split <;> exact eqv

end ViveProofs.Inference.Persistence
