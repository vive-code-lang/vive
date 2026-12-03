-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Scope
import ViveProofs.Surface.Rewrite.Arrays

/-! Forwarding preserves the defining module of each type. Same-origin
    types are spelled locally and external types receive the defining
    package and module qualifiers. -/
namespace ViveProofs.Effects.Package
open Vive.Surface (Token Decl TypeRef)
open Vive.Surface.Package
open ViveProofs.Surface.Rewrite (bind_ok pure_ok)

private def localType (m : Interface) (n : String) := m.types[n]?.map (fun d => (m,d))

private def publicType (m : Interface) (n : String) :=
  (m.types[n]?.filter (·.isPublic)).map (fun d => (m,d))

/-- Search a qualified import first and fall back to the complete
    local spelling if it has no such public type. -/
def TypeLookup (s : Scope) (m : Interface) (n : String) (out : Interface × Decl) :=
  match qualified n with
  | none => localType m n = some out
  | some (q,k) => ∃ owner, Locates s (m.imports.getD q q) owner ∧
      (publicType owner k).or (localType m n) = some out

theorem lookup_iff (ok : Coherent s) : s.type m n = .ok out ↔ TypeLookup s m n out := by
  unfold Scope.type TypeLookup
  cases path : qualified n with
  | none => cases found : m.types[n]? <;> simp [localType,found,pure_ok]
  | some pair =>
    obtain ⟨alias,member⟩ := pair
    simp only [bind_ok,←module_iff ok]
    apply exists_congr; intro owner
    refine and_congr_right fun _ => ?_
    cases picked : owner.types[member]? <;> cases found : m.types[n]? <;>
      simp [localType,publicType,picked,found,Option.filter,pure_ok]
    all_goals split <;> simp_all [pure_ok]

def Builtin (m : Interface) (t : Token) := t.text ∈ ["Bool","Bytes","Words"] ∧ t.text ∉ m.types

def spelling (here owner : Interface) (d : Decl) :=
  if owner.origin = here.origin then d.name.text else
    (owner.package.splitOn "@").head! ++ "." ++ owner.name ++ "." ++ d.name.text

def Reference (s : Scope) (here from_ : Interface) (n t : Token) :=
  (Builtin from_ n ∧ t = n) ∨ (¬Builtin from_ n ∧ ∃ owner d, TypeLookup s from_ n.text (owner,d) ∧
    t = {n with text := spelling here owner d})

theorem reference_iff (ok : Coherent s) : reexportName s m from_ n = .ok t ↔ Reference s m from_ n t := by
  unfold reexportName Reference
  have builtin : (["Bool","Bytes","Words"].contains n.text && !from_.types.contains n.text) ↔ Builtin from_ n := by
    simp [Builtin,Std.HashMap.mem_iff_contains]
  by_cases h : Builtin from_ n
  · rw [if_pos (builtin.mpr h)]
    simp only [h,not_true_eq_false,true_and,false_and,or_false,pure_ok]
    exact eq_comm
  rw [if_neg (mt builtin.mp h)]
  simp only [pure_bind,h,↓reduceIte,not_false_eq_true,false_and,true_and,false_or,bind_ok,lookup_iff ok,Prod.exists]
  apply exists_congr; intro owner
  apply exists_congr; intro d
  refine and_congr_right fun _ => ?_
  by_cases local_ : owner.origin = m.origin <;>
    simp only [spelling,beq_iff_eq,local_,↓reduceIte,pure_bind,pure_ok] <;> exact eq_comm

inductive Rebased (s : Scope) (here owner : Interface) : TypeRef → TypeRef → Prop
  | named (ref : Reference s here owner n t) : Rebased s here owner (.named n) (.named t)
  | host : Rebased s here owner (.host t) (.host t)
  | result (success : Reference s here owner x a) (error : Reference s here owner y b) :
      Rebased s here owner (.result x y) (.result a b)

theorem reexported_iff (ok : Coherent s) : reexported s m from_ t = .ok out ↔ Rebased s m from_ t out := by
  constructor
  · cases t <;> simp only [reexported,bind_ok,reference_iff ok,pure_ok]
    case named => rintro ⟨_,ref,rfl⟩; exact .named ref
    case host => rintro rfl; exact .host
    case result => rintro ⟨_,one,_,two,rfl⟩; exact .result one two
  · intro h
    cases h <;> simp only [reexported,bind_ok,reference_iff ok,pure_ok]
    case named ref => exact ⟨_,ref,rfl⟩
    case result a b => exact ⟨_,a,_,b,rfl⟩

end ViveProofs.Effects.Package
