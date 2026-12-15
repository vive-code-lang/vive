-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Nominal.Payload
import ViveProofs.CoreSyntax.Physical.Nominal.Cases
import ViveProofs.CoreSyntax.Physical.Nominal.Vtable
import ViveProofs.CoreSyntax.Physical.Nominal.Order

/-! Both variant cases and physical callback declarations give a
    sequence of named arms with ordered packed slot arguments. -/
namespace ViveProofs.CoreSyntax.Ebnf.Nominal
open Grammar.Rule (ref many)
open Physical.Nominal (Sections Slots Cases Interface initial MethodSlot)
open Vive.Frontend.RecordSource (methodFields)

private def separate (xs : List (List String)) := xs.flatMap ("|" :: ·)

private theorem separated (ws : List String) (xs : List (List String)) :
    Sections.print (ws::xs) = ws ++ separate xs := by
  induction xs generalizing ws with
  | nil => simp [Sections.print,separate]
  | cons x xs ih => simp [Sections.print,separate,ih]

private theorem rest (h : ∀ x ∈ xs, Written g (ref item) x) :
    Written g (many (.seq (.literal "|") (ref item))) (separate xs) := by
  induction xs with
  | nil => exact Written.nil
  | cons x xs ih =>
    have first := (Written.lit "|").seq (h x (.head _))
    exact first.more (ih fun y m => h y (.tail _ m))

namespace Rules

private theorem series (s : Sections ws parts) (h : ∀ x ∈ parts, Written g (ref item) x) :
    Written g (sequence item) ws := by
  rw [←s.original]
  cases parts with
  | nil => exact (s.atLeastOne rfl).elim
  | cons x xs =>
    rw [separated]
    exact (h x (.head _)).seq (rest (xs := xs) (fun y mem => h y (.tail _ mem)))

theorem sections (r : Rules g) (s : Sections ws parts) (h : ∀ x ∈ parts, Written g (ref "storage-arm") x) :
    Written g (ref "storage-arms") ws :=
  (series s h).grant (r.forms _ arms (by simp [shapes]))

open Vive.Source (memberName)

theorem item (r : Rules g) (n : Header.Name (memberName w)) (slots_ : Slots scope ps loc (Vive.Core.Syntax.Variants.payloadTypes ws) ss)
    (init : Physical.Nominal.Initialized ss) :
    Written g (ref "storage-arm") (w :: ws) :=
  ((memberWord n).seq (r.grouped slots_ init)).grant (r.forms _ arm (by simp [shapes]))

private theorem methodSlots (r : Rules g) (h : Types.Each (MethodSlot scope loc) (methodFields ws) ss) :
    Written g (many methodSlot) ws := by
  rw [Physical.Nominal.modes_order] at h
  induction ws using Physical.Nominal.modes.induct generalizing ss with
  | case1 w rest ih =>
    rw [Physical.Nominal.modes] at h
    cases h with
    | cons slot_ tail =>
      obtain ⟨_,field,_⟩ := slot_
      exact ((Written.lit "edit").present.seq (r.slot field)).more (ih tail)
  | case2 w rest plain ih =>
    rw [Physical.Nominal.modes.eq_2 w rest plain] at h
    cases h with
    | cons slot_ tail =>
      obtain ⟨_,field,_⟩ := slot_
      exact (Written.absent.seq (r.slot field)).more (ih tail)
  | case3 => exact Written.nil

theorem callbacks (r : Rules g) (ok : Interface scope raw ws out) :
    Written g (ref "vtable-members") ws := by
  obtain ⟨_,_,_,parts,each,_⟩ := ok
  apply Written.grant (link := r.forms _ methods (by simp [shapes]))
  apply series parts
  intro x mem
  obtain ⟨_,_,_,_,_,rfl,n,ss,_⟩ := each.left mem
  exact ((Written.name n).seq (r.methodSlots ss)).grant (r.forms _ method (by simp [shapes]))

theorem alternatives (r : Rules g) (ok : Cases scope raw ws as) :
    Written g (ref "storage-arms") (initial ws) := by
  obtain ⟨_,parts,each,_⟩ := ok
  apply r.sections parts
  intro x mem
  obtain ⟨_,_,_,eq,n,ss,_,init⟩ := each.left (List.mem_map.mpr ⟨x,mem,rfl⟩)
  cases x with
  | nil => contradiction
  | cons tag args =>
    obtain ⟨key,rfl⟩ := List.cons.inj eq
    exact r.item (key.symm ▸ n) ss init

theorem choice (r : Rules g) (ok : Cases scope raw ws as) (ending : Written g tail suffix) :
    Written g (.seq (mod "=") (.seq (ref "storage-arms") tail)) (ws ++ suffix) := by
  have clauses := (r.alternatives ok).seq ending
  unfold initial at clauses
  split at clauses
  · exact (Written.lit "=").present.seq clauses
  · exact Written.absent.seq clauses

end Rules
end ViveProofs.CoreSyntax.Ebnf.Nominal
