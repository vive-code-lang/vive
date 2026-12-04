-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Columns
import Std.Data.HashMap.Lemmas

/-! A parameter substitution follows existing aliases, collapses a
    common input or shares an equal incoming column. The derivations
    are erased from the map and the executable worklist. -/
namespace Vive.Core.SSA

abbrev Substitution := Std.HashMap Value Value

namespace Substitution

inductive Follows (aliases : Substitution) : Value → Value → Prop where
  | here : Follows aliases v v
  | step (hit : aliases[v]? = some w) (tail : Follows aliases w dst) : Follows aliases v dst

private abbrev Final (aliases : Substitution) (v : Value) := {w // Follows aliases v w}

private instance : Nonempty (Final aliases v) := ⟨⟨v,.here⟩⟩

private partial def chase (aliases : Substitution) (v : Value) : Final aliases v :=
  match h : aliases[v]? with
  | some other =>
    let next := chase aliases other
    ⟨next.val,.step h next.property⟩
  | none => ⟨v,.here⟩

@[inline] def resolve (aliases : Substitution) (v : Value) : Value := (chase aliases v).val

theorem follows (aliases : Substitution) (v : Value) : Follows aliases v (aliases.resolve v) := (chase aliases v).property

inductive Derives (initial : Substitution) (ps : Array Parameter) : Value → Value → Prop where
  | id : Derives initial ps v v
  | seed (h : initial[v]? = some w) : Derives initial ps v w
  | trans (a : Derives initial ps v w) (b : Derives initial ps w x) : Derives initial ps v x
  | uniform (member : p ∈ ps) (norm : Value → Value) (valid : ∀ k, Derives initial ps k (norm k))
      (selected : p.uniform? norm = some v) : Derives initial ps p.value v
  | merge (source : p ∈ ps) (target : q ∈ ps) (norm : Value → Value) (valid : ∀ k, Derives initial ps k (norm k))
      (same : p.column norm = q.column norm) : Derives initial ps p.value q.value

def Explains (initial : Substitution) (ps : Array Parameter) (aliases : Substitution) :=
  ∀ k v, aliases[k]? = some v → Derives initial ps k v

theorem Explains.path (valid : Explains initial ps a) (h : Follows a v w) : Derives initial ps v w := by
  induction h with
  | here => exact .id
  | step hit _ ih => exact (valid _ _ hit).trans ih

theorem Explains.resolve (valid : Explains initial ps a) (v) : Derives initial ps v (a.resolve v) :=
  valid.path (follows _ _)

abbrev Tracked (initial : Substitution) (ps : Array Parameter) := {a : Substitution // Explains initial ps a}

def Tracked.start (initial : Substitution) (ps : Array Parameter) : Tracked initial ps :=
  ⟨initial,fun _ _ h => .seed h⟩

abbrev Edit (initial : Substitution) (ps : Array Parameter) :=
  {pair : Value × Value // Derives initial ps pair.1 pair.2}

@[inline] def Tracked.apply (s : Tracked initial ps) (e : Edit initial ps) : Tracked initial ps :=
  ⟨s.val.insert e.1.1 e.1.2,by
    intro k v hit
    rw [Std.HashMap.getElem?_insert] at hit
    split at hit
    · rename_i eq
      cases eq_of_beq eq; cases hit
      exact e.property
    exact s.property _ _ hit⟩

end Substitution
end Vive.Core.SSA
