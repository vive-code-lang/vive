-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Selection

/-! The ordinary scan includes each published procedure. Generic
    examples use word parameters, or the declared floating widths and
    explicit method bindings. The selector accepts other type tuples
    through Query. Batched callers share admission; an invalid group
    is split until its individual failures can be reported. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

variable {lib : Inventory files}

/-- Concrete bindings take precedence. Otherwise sample both precisions
    of floating parameters with the default word for other parameters. -/
def examples (e : Entry lib) : List (List Ty) :=
  match e.val.signature.methodBindings? with
  | some (fst::rest) => fst::rest
  | _ =>
    let ps := e.val.signature.floatParams
    if ps.isEmpty then [List.replicate e.val.proc.params.length .word]
    else floatPrecisions.map fun width => e.val.proc.params.map fun n =>
      if ps.contains n then Ty.fp width else Ty.word

def requests (lib : Inventory files) :=
  lib.exports.attach.flatMap (fun e => (examples e).map (Query.mk e))
theorem requested (d : Entry lib) : ∃ q∈requests lib, q.authored=d := by
  have pos : examples d≠[] := by
    unfold examples; split
    · simp
    · dsimp only
      split <;> simp [floatPrecisions]
  obtain ⟨t,ts,eq⟩ := List.exists_cons_of_ne_nil pos
  refine ⟨⟨d,t⟩,List.mem_flatMap.mpr ⟨d,List.mem_attach _ _,?_⟩,rfl⟩
  exact List.mem_map.mpr ⟨t,by simp [eq],rfl⟩

abbrev Answer (lib : Inventory files) := Sigma (fun q : Query lib => Result (Selected q))
def many (u : Prepared lib) (qs : List (Query lib)) : List (Answer lib) :=
  let read := u.reader
  let direct := (ordinary lib).reader
  qs.map (fun q => ⟨q,if q.direct then direct q else read q⟩)
def batch (lib : Inventory files) (qs : List (Query lib)) : List (Answer lib) :=
  if qs.all Query.direct then many (ordinary lib) qs
  else match prepare lib qs with
    | .ok u => many u qs
    | .error cause =>
      if 1<qs.length then
        batch lib (qs.take (qs.length/2)) ++ batch lib (qs.drop (qs.length/2))
      else qs.map (fun q => ⟨q,.error cause⟩)
termination_by qs.length
decreasing_by all_goals simp_wf; omega

@[simp] private theorem many_exact (u : Prepared lib) (qs) : (many u qs).map Sigma.fst=qs := by
  simp [many,Function.comp_def]

theorem enumerated (lib : Inventory files) (qs) : (batch lib qs).map Sigma.fst=qs := by
  induction qs using batch.induct lib <;> rw [batch] <;>
    simp_all only [↓reduceIte, many_exact, List.map_append, Bool.false_eq_true] <;> simp_all [Function.comp_def]

def scan (lib : Inventory files) := batch lib (requests lib)
theorem covered (lib : Inventory files) (d : Entry lib) : ∃ a∈scan lib, a.1.authored=d := by
  obtain ⟨q,k,e⟩ := requested d
  rw [←enumerated lib (requests lib)] at k
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp k
  exact ⟨a,h,e⟩

end ViveProofs.Libraries.Authored
