-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Delimited

/-! Emit the punctuation between the components of a physical
    word as reference terminals. Each component may expand into
    its own sequence with the same packed spelling. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Text (Delimited)
open Grammar (Rules Rule)

def pieces (sep : Char) (expand : String → List String) (s : String) :=
  [String.singleton sep].intercalate ((s.splitOn (String.singleton sep)).map expand)

def Preserves (expand : String → List String) := ∀ w, pack (expand w) = w

def Emits (expand : String → List String) (g : Rules) (r : Rule) := ∀ w, Packed g r w → Accepts g r (expand w)

namespace Pieces

private theorem one (sep : α) (w : List α) : [sep].intercalate [w] = w := by simp [List.intercalate,List.intersperse]

private theorem next (sep : α) (w : List α) (ws : List (List α)) (h : ws ≠ []) :
    [sep].intercalate (w::ws) = w ++ [sep] ++ [sep].intercalate ws := by
  cases ws <;> simp_all [List.intercalate,List.intersperse]

theorem pair {s : String} (h : Delimited sep s.toList [x,y]) :
    pieces sep f s = f x ++ [String.singleton sep] ++ f y := by
  unfold pieces
  rw [(Text.splitOn_iff _ _).mpr h]
  simp [List.intercalate,List.intersperse]

theorem preserves (h : Preserves f) : Preserves (pieces sep f) := by
  have gather (src : List Char) (ws : List String) (d : Delimited sep src ws) :
      pack ([String.singleton sep].intercalate (ws.map f)) = String.mk src := by
    induction d with
    | last => rw [List.map_cons,List.map_nil,one,h]
    | more _ n ih =>
      rw [List.map_cons,next _ _ _ (by simpa using n.nonempty),pack_append,pack_append,pack_one,ih,h]
      apply String.ext
      simp [String.singleton]
  exact fun w => gather _ _ ((Text.splitOn_iff w sep).mp rfl)

def atom (s : String) := [s]

theorem packed : Preserves atom := pack_one

theorem atomic : Emits atom g (.token k) := fun _ h => .token (Packed.atomic.mp h)

theorem alternative (a : Emits f g x) (b : Emits f g y) : Emits f g (.alt x y) := by
  intro _ ok
  rcases Packed.alt_iff.mp ok with h|h
  · exact .left (a _ h)
  · exact .right (b _ h)

theorem separated (a : Packed.Excludes g head sep) (b : Packed.Excludes g item sep)
    (first : Emits f g head) (later : Emits f g item) : Emits (pieces sep f) g (Ebnf.separated sep head item) := by
  have step (ws : List String) (w : String) (a : Rule) (one_ : Accepts g a (f w))
      (all : ∀ s ∈ ws, Packed g item s) :
      Accepts g (Ebnf.separated sep a item) ([String.singleton sep].intercalate ((w::ws).map f)) := by
    induction ws generalizing w a with
    | nil =>
      rw [List.map_cons,List.map_nil,one]
      exact sequence.mpr ⟨_,[],(List.append_nil _).symm,one_,.nil⟩
    | cons x xs ih =>
      obtain ⟨elem,rest⟩ := List.forall_mem_cons.mp all
      obtain ⟨ys,zs,split_,y,z⟩ := sequence.mp (ih x item (later _ elem) rest)
      rw [List.map_cons,next _ _ _ (by simp),split_,List.append_assoc]
      have more : Accepts g (.seq (.literal (String.singleton sep)) item) ([String.singleton sep] ++ ys) :=
        .seq (literal_iff.mpr rfl) y
      rw [←List.append_assoc [String.singleton sep] ys zs]
      exact .seq one_ (.more more z)
  intro s h
  obtain ⟨x,xs,d,p,q⟩ := (Packed.separated_iff a b).mp h
  rw [pieces,(Text.splitOn_iff _ _).mpr d]
  exact step xs x head (first _ p) q

theorem exact_iff (h : Preserves f) (p : Emits f g term) : Accepts g term (f s) ↔ Packed g term s :=
  ⟨fun ok => ⟨_,ok,(h s).symm⟩,p s⟩

end Pieces
end ViveProofs.CoreSyntax.Ebnf
