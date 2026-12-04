-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Claims.Issued
import ViveProofs.Effects.Package.Claims.Frames

/-! Each generated adapter for a frame call is inserted into
    the private name overlay. The linked adapter uses the
    file’s four-component key even when its source is qualified. -/
namespace ViveProofs.Effects.Package.Grants
open Vive.Surface Vive.Surface.Package
open LocalUnits (bindFrame Bindings bundle)
open Claims (Imports Encoded Context)
open Std (HashMap)

private theorem member {α β : Type} {init : α} (p : α → Prop) (q : β → Prop) (step : α → β → α)
    (move : ∀ a b, p a ∨ q b → p (step a b)) (xs : List β) (h : p init ∨ ∃ b ∈ xs, q b) : p (xs.foldl step init) := by
  induction xs generalizing init with
  | nil => simpa using h
  | cons x xs ih =>
    apply ih
    rcases h with old | ⟨b,found,key_⟩
    · exact .inl (move _ _ (.inl old))
    rcases List.mem_cons.mp found with rfl|mem
    · exact .inl (move _ _ (.inr key_))
    · exact .inr ⟨b,mem,key_⟩

theorem calls {rows : Imports} (hit : x ∈ rows) : x.1.name.text ∈ Preparation.calls m p rows := by
  rw [Preparation.calls,LocalUnits.bindings,←Array.foldl_toList]
  refine member (fun (bs : Bindings) => x.1.name.text ∈ bs.calls) (fun y => y = x) (bindFrame m p) ?_ _
    (.inr ⟨x,Array.mem_toList.mpr hit,rfl⟩)
  intro a b h
  rcases h with h|rfl <;> simp_all [bindFrame]

theorem overlay_frame {k : String} (hit : k ∈ frame) : k ∈ (linkContext s m file u frame).privateNames := by
  rw [linkContext,HashMap.fold_eq_foldl_toList]
  have seen : (k,frame[k]) ∈ frame.toList := HashMap.mem_toList_iff_getElem?_eq_some.mpr (HashMap.getElem?_eq_some_getElem (h' := hit))
  refine member (fun (ns : Claims.Names) => k ∈ ns) (fun y : String × String => y.1 = k) (fun ns y => ns.insert y.1 y.2)
    ?_ _ (.inr ⟨_,seen,rfl⟩)
  intro a b h
  rcases h with old|eq <;> simp_all

theorem assigned (view : Context) (name_ : view.privateNames[t.text]? = some n)
    (pass : view.resolve t = .ok u) : u.text = n := by
  unfold Vive.Surface.Package.Names.resolve at pass
  by_cases bad : t.text.startsWith "mixed_" && view.local t.text == t.text
  · rw [if_pos bad] at pass; contradiction
  simp only [if_neg bad,pure_bind,name_] at pass
  cases pass
  rfl

theorem frame {rows : Imports} (mem : x ∈ rows) (proc : Claims.Procedure x.1)
    (read : linkDeclaration (linkContext scope m file u (Preparation.calls m file rows)) x.1 = .ok r) :
    r.name.text = unitSymbol m file x.1.name.text := by
  let ctx := linkContext scope m file u (Preparation.calls m file rows)
  have has : x.1.name.text ∈ ctx.privateNames := overlay_frame (calls mem)
  have slot := HashMap.getElem?_eq_some_getElem (h' := has)
  have valid : Encoded m file ctx.privateNames := (Claims.context (Claims.call_names m file rows {})).1
  obtain ⟨f,val⟩ := proc
  exact (assigned ctx slot (Claims.callable read val).1).trans (valid _ _ slot)

end ViveProofs.Effects.Package.Grants
