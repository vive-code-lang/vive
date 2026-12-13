-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Aliases
import Vive.Core.Result.Lists
import ViveProofs.CoreSyntax.Types.Expression

/-! All integer intervals occurring inside a resolved type fit their signed or unsigned storage. -/
namespace ViveProofs.CoreSyntax.Types.Intervals
open Vive.Core Result
open Arithmetic (Representable)

inductive Ranged : Ty → Prop
  | integer {d : IntType} (valid : Representable d.storage) : Ranged (.integer d)
  | word : Ranged .word
  | octet : Ranged .octet
  | boolean : Ranged .boolean
  | owner : Ranged .owner
  | bytes : Ranged .bytes
  | mutbytes : Ranged .mutbytes
  | packedBytes : Ranged (.packedBytes w f)
  | span : Ranged .span
  | fp : Ranged (.fp p)
  | host : Ranged (.host kind)
  | var : Ranged (.var name)
  | named (items : ∀ t ∈ ts, Ranged t) : Ranged (.named name ts)
  | array (elem : Ranged t) : Ranged (.array n t)
  | arrayPrefix (elem : Ranged t) : Ranged (.arrayPrefix n t)
  | view (elem : Ranged t) : Ranged (.view w t)
  | cell (elem : Ranged t) : Ranged (.cell t)
  | buf (elem : Ranged t) : Ranged (.buf t)
  | slots (elem : Ranged t) : Ranged (.slots t)
  | compact (elem : Ranged t) : Ranged (.compact t)
  | ref (elem : Ranged t) : Ranged (.ref t)
  | slice (elem : Ranged t) : Ranged (.slice t)
  | destinations (elem : Ranged t) : Ranged (.destinations t)
  | destination (elem : Ranged t) : Ranged (.destination t)

theorem full (r : IntRep) : Representable (.full r) := by
  obtain ⟨s,w⟩ := r
  cases s <;> cases w <;> unfold Representable <;> decide

theorem Ranged.domain (h : Ranged ty) (eq : ty.intDomain? = some d) : Representable d := by
  cases h <;> cases eq <;> first | assumption | exact full _

theorem Ranged.ofIntDomain (h : Representable d) : Ranged (.ofIntDomain d) := by
  unfold Ty.ofIntDomain; split
  · exact .octet
  exact .integer h

def Bound (xs : List (String × Ty)) := ∀ p ∈ xs, Ranged p.2

theorem Bound.lookup (ok : Bound xs) (hit : xs.lookup n = some v) : Ranged v := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.lookup] at hit
    split at hit
    · cases hit; exact ok _ (.head _)
    exact ih (fun _ h => ok _ (.tail _ h)) hit

theorem Bound.vars (ps : List String) : Bound (ps.map fun x => (x,Ty.var x)) := by
  intro p h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact .var

theorem Ranged.instantiate (h : Ranged t) (bound : Bound xs) : Ranged (TypeScope.instantiate xs t) := by
  induction h <;> simp only [TypeScope.instantiate]
  case var name =>
    cases got : xs.lookup name
    · exact .var
    exact bound.lookup got
  case named ih =>
    apply Ranged.named
    intro ty hit
    obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hit
    exact ih _ mem
  case slice t _ ih =>
    generalize eq : TypeScope.instantiate xs t = elem at ih ⊢
    cases elem <;> try exact .slice ih
    rename_i kind
    cases kind <;> first | exact .host | exact .slice ih
  all_goals constructor <;> assumption

inductive Parsed : TypeExpr → Prop
  | integer (fit : Representable d) : Parsed (.integer d)
  | array (elem : Parsed t) : Parsed (.array n t)
  | app (args : ∀ x ∈ xs, Parsed x) : Parsed (.app n xs)

private theorem children (h : Each (fun (_ : String) t => Parsed t) args ts) : ∀ x ∈ ts, Parsed x := by
  induction h with
  | nil => simp
  | cons first _ ih => exact List.forall_mem_cons.mpr ⟨first,ih⟩

theorem parsed (read : TypeExpr.read s = .ok t) : Parsed t :=
  Form.induct (P:=fun _ t => Parsed t) (read_iff.mp read) (fun _ _ _ x => .array x)
    (fun _ x => .app (by simpa using x))
    (fun _ h => .integer (Arithmetic.parseRange_representable ((Arithmetic.parseRange_iff ..).mpr h)))
    (fun _ _ args => .app (children args))

end ViveProofs.CoreSyntax.Types.Intervals
