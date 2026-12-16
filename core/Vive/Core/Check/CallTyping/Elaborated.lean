-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.HomeBodies
import Vive.Core.Check.CallTyping.Materialize

/-! A call recovered by PC from an elaborated body has a complete
    resolver derivation against a prefix of its published slots. -/
namespace Vive.Core.Check.CallTyping
open Elaboration Result

private theorem line (hit : prepareLine p scope methods d visible names b pc site = .ok out)
    (prior : Ready p scope methods d visible b) : Ready p scope methods d visible out := by
  unfold prepareLine at hit
  obtain ⟨inv,_,rest⟩ := bind_ok hit
  cases inv with
  | some _ => exact materialize prior (by simpa only [bind_pure] using rest)
  | none =>
    obtain ⟨_,_,rest⟩ := bind_ok rest
    obtain ⟨⟨state,l⟩,inputs,rest⟩ := bind_ok rest
    have first : Preserves b state := by
      apply forIn_inv inputs (fun st => Preserves b st.1) (.refl _)
      intro i _ st _ before step
      obtain ⟨⟨builder,_⟩,lit,done⟩ := bind_ok step
      cases done
      exact before.trans (preserved_literal lit)
    obtain ⟨⟨places,site⟩,add,done⟩ := bind_ok rest
    cases done
    apply (prior.move first).move
    exact ⟨⟨rfl,(Homes.operation add).pref⟩,rfl⟩

theorem shiftCalls_lookup (calls : Std.TreeMap Nat (Op × Continuation)) (cut size j : Nat) (v : Op × Continuation) :
    (shiftCalls calls cut size)[j]? = some v ↔
      ∃ i, (if i < cut then i else i + size) = j ∧ calls[i]? = some v := by
  let at_ (i : Nat) := if i < cut then i else i + size
  have unique {i k : Nat} (same : at_ i = at_ k) : i = k := by
    unfold at_ at same
    split at same <;> split at same <;> omega
  let insert := fun (t : Std.TreeMap Nat (Op × Continuation)) (x : Nat × (Op × Continuation)) =>
    t.insert (at_ x.1) x.2
  have fill (xs : List (Nat × (Op × Continuation))) (sub : xs ⊆ calls.toList)
      (t : Std.TreeMap Nat (Op × Continuation))
      (prior : t[j]? = some v → ∃ i, at_ i = j ∧ calls[i]? = some v) :
      (xs.foldl insert t)[j]? = some v ↔ t[j]? = some v ∨ ∃ i, at_ i = j ∧ (i,v) ∈ xs := by
    induction xs generalizing t with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨k,w⟩ := x
      have hw := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (sub (List.mem_cons_self ..))
      have keep : (insert t (k,w))[j]? = some v ↔ t[j]? = some v ∨ (at_ k = j ∧ w = v) := by
        simp only [insert,Std.TreeMap.getElem?_insert]
        by_cases h : at_ k = j
        · by_cases old : t[j]? = some v
          · obtain ⟨i,e,ok⟩ := prior old
            have : i = k := unique (e.trans h.symm)
            subst i
            simp_all
          · simp_all
        · simp [h]
      have pass : (insert t (k,w))[j]? = some v → ∃ i, at_ i = j ∧ calls[i]? = some v := by
        intro entry
        rcases keep.mp entry with old | ⟨pos,rfl⟩
        · exact prior old
        · exact ⟨k,pos,hw⟩
      rw [List.foldl_cons,ih (fun _ mem => sub (List.mem_cons_of_mem _ mem)) _ pass, keep]
      simp only [List.mem_cons,Prod.mk.injEq]
      simp only [and_or_left,exists_or,or_assoc]
      rw [show (∃ x, at_ x = j ∧ x = k ∧ v = w) ↔ at_ k = j ∧ w = v from
        ⟨fun ⟨_,pos,rfl,e⟩ => ⟨pos,e.symm⟩,fun ⟨pos,e⟩ => ⟨k,pos,rfl,e.symm⟩⟩]
  unfold shiftCalls
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  change (calls.toList.foldl insert {})[j]? = some v ↔ _
  rw [fill _ (by simp) _ (by simp)]
  simp [Std.TreeMap.mem_toList_iff_getElem?_eq_some,at_]

theorem Ready.schedule (h : Ready p scope methods d v b) : Ready p scope methods d v (b.schedule d xs n).1 := by
  apply Builder.schedule_inv (fun b _ => Ready p scope methods d v b) h
  intro b xs pc h
  simp only [Builder.reissue]
  refine ⟨h.1,fun pc op c hit => ?_⟩
  obtain ⟨i,_,ok⟩ := (shiftCalls_lookup ..).mp hit
  exact h.2 _ _ _ ok

private theorem lines (hit : prepareLines p scope methods d names = .ok (out,starts)) :
    Ready p scope methods d (ValueInputs.bodyScope d) out := by
  simp only [prepareLines,Frames.ofBody_eq,foldLines] at hit
  simp only [Std.Range.forIn'_eq_forIn'_range',bind_pure] at hit
  apply Result.forIn'_inv hit (fun st => Ready p scope methods d (ValueInputs.bodyScope d) st.1) ⟨At.initial _,Table.empty⟩
  intro pos _ st _ ready step
  obtain ⟨_,run,step⟩ := bind_ok step
  obtain ⟨_,ok,run⟩ := bind_ok run
  cases step
  cases run
  exact (line (of_mapError ok) ready).schedule

theorem Issued.align (h : Issued p s ms d v frame op)
    (target : d.layoutSite = e.layoutSite) (origin : v.origin = e.origin) (params : v.params = e.params) :
    Issued p s ms e e frame op := by
  obtain ⟨read,seq,bounds,src,args,retained,resolved⟩ := h
  exact .mk (target ▸ read) seq bounds (src.trans origin) (args.trans params) retained resolved

private theorem scope_header (d : Proc) :
    (ValueInputs.bodyScope d).origin = d.origin ∧ (ValueInputs.bodyScope d).params = d.params := by
  simp only [ValueInputs.bodyScope,Id.run]
  split <;> exact ⟨rfl,rfl⟩

def Originals (d : Proc) (matches_ : MatchResults) := matches_.originals d <+: d.locals

theorem originals (hit : matchCalls rs s d = .ok (q,results)) : Originals q results := by
  obtain ⟨m,orig⟩ := Admission.matched_frame hit
  obtain ⟨more,full,_⟩ := m.locals
  unfold Originals
  rw [orig,full]
  exact List.prefix_append ..

private theorem finish (ok : At (ValueInputs.bodyScope d) b) (prefix_ : originals_ <+: d.locals) :
    Homes.cells (b.finish d originals_ starts).decl = Homes.frame b.slots := by
  obtain ⟨tail,shape⟩ := prefix_
  have prev : (d.args ++ originals_).map Homes.cell <+: Homes.cells d := by
    simp only [Homes.cells,Proc.slots,←shape,←List.append_assoc,List.map_append]
    exact List.prefix_append ..
  have keep := ok.2
  have body : Homes.cells (ValueInputs.bodyScope d) = Homes.cells d := by simpa [Homes.frame] using Homes.scope_cells d
  rw [body] at keep
  let xs := d.args ++ originals_
  change (d.args ++ (originals_ ++ (b.slots.extract xs.length b.slots.size).toList)).map Homes.cell = _
  rw [←List.append_assoc]
  exact Homes.suffix xs _ (prev.trans keep)

theorem prepared (hit : prepare p scope methods d matches_ = .ok b) (start : Originals d matches_)
    (member : b.callAt pc = some (op,edge)) :
    Issued p scope methods b.decl b.decl (Homes.cells b.decl) op := by
  simp only [prepare,prepareWithLabels,Option.elim_none,pure_bind] at hit
  split at hit
  · obtain ⟨⟨b,starts⟩,run,hit⟩ := bind_ok hit
    obtain ⟨places,placed,hit⟩ := bind_ok hit
    obtain ⟨_,_,hit⟩ := bind_ok hit
    cases hit
    let ordered := {b with toBuilder := places}
    have keep : Preserves b ordered := ⟨⟨rfl,(Homes.priorityPlaces placed).pref⟩,rfl⟩
    have ok := (lines run).move keep
    simp only [Body.callAt] at member
    split at member <;> try contradiction
    let target := (ordered.finish d (matches_.originals d) starts).decl
    change Issued p scope methods target target (Homes.cells target) op
    rw [finish (starts := starts) ok.1 start]
    exact (ok.2 _ _ _ member).align rfl (scope_header d).1 (scope_header d).2
  · cases hit
    simp [Body.callAt] at member

end Vive.Core.Check.CallTyping
