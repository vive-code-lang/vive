-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.Members
import Vive.Core.Check.Flow.Products.Registry
import Vive.Core.Typing.Delta.Overlay

/-! The initial payload write and the subsequent assignments of
    nested and borrowed positions agree with the per-field write
    rule for an unpack, including a retained partition at its home. -/
namespace Vive.Core.Check.Flow.Product

open Typing (Env HasOperands issued fillGroup writeState)
open Result

variable {c : TransferScope} {g : Env} {s : Live} {ids : List Nat}

private def loans (g : Env) (ids : List Nat) := ids.filter fun i => (g.ty i).isLoan

private theorem overlay (h : Members g ids bindings) :
    let w := writeState g (.unpack src ids)
    let opened := fillGroup base ids (fun _ => .live)
    fillGroup (bindings.foldl (fun live pair => live.set! pair.1 (.borrowed pair.2)) opened) (loans g ids) w =
      fillGroup base ids w := by
  dsimp only
  let w := writeState g (.unpack src ids)
  have same : ∀ p ∈ bindings, w p.1 = .borrowed p.2 := by
    intro p mem
    obtain ⟨_,no,root⟩ := h.located _ mem
    simp [w,writeState,Typing.writeRoots,no,root,Id.run,pure]
  rw [Typing.fill_pairs _ same,←Typing.fill_append]
  apply Typing.fill_overlay
  · intro i mem
    rcases List.mem_append.mp mem with a | b
    · obtain ⟨p,hit,rfl⟩ := List.mem_map.mp a
      exact (h.located _ hit).1
    exact (List.mem_filter.mp b).1
  intro i mem miss
  have no : (g.ty i).isLoan = false := Bool.eq_false_iff.mpr fun yes =>
    miss (List.mem_append_right _ (List.mem_filter.mpr ⟨mem,yes⟩))
  have root : g.roots i = none := by
    cases eq : g.roots i <;> try rfl
    exact (miss (List.mem_append_left _ (h.covered _ mem no (by simp [eq])))).elim
  simp [w,writeState,Typing.writeRoots,no,root,Id.run,pure]

private def Opened (g : Env) (s base : Live) (src : Nat) (ids : List Nat) (out : Live) :=
  out = fillGroup base ids (writeState g (.unpack src ids)) ∧ ∀ i ∈ ids, Supplied g s (.unpack src ids) i

private theorem available {f : Result α} {action : Result β} {flag : Bool}
    (h : (if flag then action else f >>= fun _ => action) = .ok v) : action = .ok v := by
  split at h
  · exact h
  obtain ⟨_,_,h⟩ := bind_ok h
  exact h

private theorem Matched.positions (h : Matched c g) (schema : Schema g) (types : HasOperands g (.unpack src ids))
    (none_ : DirectFields g src ids)
    (run : openPositions c s (fillGroup base ids (fun _ => .live)) src ids = .ok out) : Opened g s base src ids out := by
  dsimp only [openPositions] at run
  cases named : (c.slot src).origins <;> simp only [named] at run
  · cases Except.ok.inj run
    have own := h.none_ _ named
    refine ⟨Typing.fill_same (fun i mem => ?_),?_⟩
    · simp [writeState,Typing.writeRoots,own,none_ own i mem,Id.run,pure]
    simp [Supplied,Typing.writeRoots,own]
  obtain ⟨root,hit,run⟩ := bind_ok run
  have same := h.named _ _ root named hit
  rcases schema.root_shape (Bounded.unpack types).1 (Typing.fields_own types.1.2) same with ⟨parent,rfl⟩ | ⟨a,b,rfl⟩
  · simp only [LoanOrigin.first,pure_bind,bind_pure,h.ty] at run
    obtain ⟨paths,nested,run⟩ := bind_ok run
    obtain ⟨post,from_⟩ := lend_fields h.toParents (available run)
    have paths_ := h.members types.1.2 nested
    have output := overlay (base:=base) (src:=src) paths_
    have eq : ∀ i ∈ loans g ids, issued g i (.exact parent none) = writeState g (.unpack src ids) i := by
      intro i hi
      have loan := (List.mem_filter.mp hi).2
      simp [writeState,Typing.writeRoots,loan,same,Id.run,pure]
    refine ⟨post.trans ((Typing.fill_same eq).trans output),fun i mem => ?_⟩
    by_cases loan : (g.ty i).isLoan
    · simpa [Supplied,Typing.writeRoots,loan,same] using from_ i (List.mem_filter.mpr ⟨mem,loan⟩)
    simp [Supplied,Typing.writeRoots,loan]
  simp only [LoanOrigin.first] at run
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨paths,built,done⟩ := bind_ok run
  obtain ⟨members,no⟩ := h.paired_members schema types built
  have empty : loans g ids = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    simp [no i hi]
  have output := overlay (base:=base) (src:=src) members
  rw [empty] at output
  exact ⟨(Except.ok.inj done).symm.trans output,fun i mem => by simp [Supplied,Typing.writeRoots,no i mem]⟩

private theorem payload (ran : transfer c pc blocked s (.unpack src ids) = .ok out) :
    ∃ opened, openPayload c s src ids (partition c.slot src ids) = .ok opened ∧
      openPositions c s opened src ids = .ok out.1 ∧ out.2 = s := by
  dsimp only [transfer] at ran
  obtain ⟨_,action,post⟩ := bind_ok ran
  cases Except.ok.inj post
  split at action
  all_goals
    obtain ⟨_,_,action⟩ := bind_ok action
    obtain ⟨_,_,action⟩ := bind_ok action
    obtain ⟨opened,built,action⟩ := bind_ok action
    exact ⟨opened,built,action,rfl⟩

private theorem unpack_result (unique : src ∉ ids) :
    Typing.result g s (.unpack src ids) true =
      fillGroup (s.setIfInBounds src (Typing.takeState g s (.unpack src ids))) ids (writeState g (.unpack src ids)) := by
  rw [Typing.result_edits (by rfl),Typing.changes_unpack,Typing.apply_tail,Typing.group_apply,Typing.group_comm (.inl unique)]

theorem Matched.unpack_out (h : Matched c g) (schema : Schema g) (roles : Typing.PairRoles g.records)
    (types : HasOperands g (.unpack src ids)) (ran : transfer c pc blocked s (.unpack src ids) = .ok out) : Output g s (.unpack src ids) out := by
  obtain ⟨opened,built,done,no⟩ := payload ran
  have layout := h.toProducts.payload (s:=s) src ids
  unfold Ensures at layout
  rw [layout _ built] at done
  obtain ⟨post,parts⟩ := h.positions schema types (schema.direct_unpack roles types) done
  refine ⟨Prod.ext ?_ no,field_sources parts (xs:=[(src,.vacant)]) (by simp) (by simp)⟩
  rw [unpack_result (List.nodup_cons.mp types.1.1).1]
  exact post

end Vive.Core.Check.Flow.Product
