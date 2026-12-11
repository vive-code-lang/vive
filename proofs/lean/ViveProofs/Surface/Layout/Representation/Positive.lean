-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Representation.Nesting
import ViveProofs.Surface.Layout.Representation.Sizes
import ViveProofs.Surface.Layout.Representation.Frontend

/-! Every type has positive physical width in the ordinary source
    frontend, including deeply nested records and alternatives. -/
namespace ViveProofs.Surface.Layout.Representation
open Vive.Surface Vive.Surface.Layout Vive.Surface.Layout.Values Order

theorem Sized.record {n : String} {fs : Fields} (p : Sized e) (src : e.records[n]? = some fs) : 0 < fs.size := by
  obtain ⟨_,at_,yes⟩ := p .product n (by
    simp [stored,Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,src])
  cases Option.some.inj (at_.symm.trans src)
  exact yes

theorem Sized.variant {n : String} {vs : Variants} (p : Sized e) (src : e.sums[n]? = some vs) : 0 < vs.size := by
  obtain ⟨_,at_,yes⟩ := p .variant n (by
    simp [stored,Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,src])
  cases Option.some.inj (at_.symm.trans src)
  exact yes

theorem Sized.alternatives (p : Sized e) (o : e.isOutcome t) : 0 < (e.alternatives t).size := by
  cases t with
  | result => simp [TypeEnv.alternatives]
  | named n =>
    cases src : e.sums[n]? with
    | none => simp [TypeEnv.isOutcome,Std.HashMap.contains_eq_isSome_getElem?,src] at o
    | some a =>
      simpa [TypeEnv.alternatives,Std.HashMap.getD_eq_getD_getElem?,src] using p.variant src
  | _ => cases o

theorem Sized.arms (p : Sized e) (o : e.isOutcome t) : 0 < (Layout.arms e t).size := by
  rw [Positions.arms_eq,Array.size_mapIdx]
  exact p.alternatives o

def Positive (e : TypeEnv) := ∀ t, 0 < e.width t

theorem positive (shape : Certified e) (rows : Sized e) : Positive e := by
  intro t
  induction t using shape.nesting.induction with
  | h t ih =>
    cases t with
    | result x y => rw [(shape.result x y).1];omega
    | named k =>
      cases rec_ : e.records[k]? with
      | some fs =>
        have size := rows.record rec_
        rw [(shape.product rec_).1]
        split
        · rw [Positions.product_spec]
          cases eq : fs.toList with
          | nil =>
            have no := congrArg List.length eq
            simp only [Array.length_toList,List.length_nil] at no
            omega
          | cons field tail =>
            have m : field ∈ fs := Array.mem_toList.mp (by simp [eq])
            have inside : Nested e field.2 (.named k) := by
              rw [Nested,record_members rec_]
              exact Array.mem_map.mpr ⟨field,m,rfl⟩
            have start := ih field.2 inside
            rw [Positions.weight]
            omega
        · decide
      | none =>
        cases sum : e.sums[k]? with
        | some vs => rw [(shape.variant sum).1];omega
        | none =>
          have v : ¬Vertex e k := by simp [Vertex,Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,rec_,sum]
          rw [(shape.single v).1];decide
    | _ => rw [←shape.width]; exact Nat.zero_lt_one

structure CompleteSource (e : TypeEnv) : Prop where
  certified : Certified e
  sized : Sized e

theorem CompleteSource.positive (c : CompleteSource e) : Positive e := Representation.positive c.certified c.sized

theorem CompleteSource.slots (c : CompleteSource e) (ty) : 0 < carrierCount e ty := by
  unfold carrierCount
  split <;> first | exact Nat.zero_lt_one | exact c.positive ty

theorem from_documents (docs : Effects.Link.Documents graph)
    (ok : Frontend.admit graph provider opts = .ok front) (ordinary : front.operations = none) :
    CompleteSource front.checked.types :=
  ⟨documented docs ok ordinary, documented_sizes docs ok ordinary⟩

theorem source_program (run : Diagnostics.Editor.Returned (Program.loadWith path opts saved) u p v)
    (ordinary : p.operations = none) : CompleteSource p.checked.types := by
  obtain ⟨g,_,load,prog⟩ := Diagnostics.Editor.Returned.then_.mp run
  obtain ⟨_,ok⟩ := Diagnostics.Editor.Navigation.of_graph prog
  exact from_documents (Diagnostics.Editor.Navigation.documents load) ok ordinary

end ViveProofs.Surface.Layout.Representation
