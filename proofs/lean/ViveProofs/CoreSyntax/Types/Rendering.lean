-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Types.Rendering.Numbers

/-! Type labels in object symbols are read by the same grammar as
    source annotations. Alias-free resolutions are stable under printing
    when integer storage names are available to range normalization. -/
namespace ViveProofs.CoreSyntax.Types.Rendering
open Vive.Core

private theorem components {ys : List Ty} (read : ∀ y ∈ ys, Printed scope y) :
    ∃ es, Each Form (ys.map Ty.spelling) es ∧ Each (Meaning (scope.resolveApp [])) es ys := by
  induction ys with
  | nil => exact ⟨[],.nil,.nil⟩
  | cons y ys ih =>
    obtain ⟨e,syntax_,ty⟩ := (read y List.mem_cons_self).means
    obtain ⟨es,forms,types⟩ := ih (fun z m => read z (List.mem_cons_of_mem _ m))
    exact ⟨e::es,.cons syntax_ forms,.cons ty types⟩

private def Formatted (name : String) (ts : List Ty) (result : Ty) :=
  result.spelling = applied name (ts.map Ty.spelling) ∨
    ∃ x, name = "slice" ∧ ts = [x] ∧ result.spelling = "slice." ++ x.spelling

private theorem naturalName {n : String} {r : IntRep} (hit : IntRep.ofName? n = some r) :
    (IntDomain.full r).spelling = n := by
  unfold IntRep.ofName? IntRep.byName? at hit
  split at hit <;> cases hit <;> rfl

private theorem builtin (h : TypeExpr.builtinAtom n = some t) : t.spelling = n := by
  unfold TypeExpr.builtinAtom at h
  simp only [IntRep.byName?_eq_map] at h
  split at h <;> first
    | (cases h; rw [Ty.spelling,Ty.spell] <;> rfl)
    | (obtain ⟨_,pick,rfl⟩ := Option.map_eq_some'.mp h; rw [Ty.spelling,Ty.spell]; exact naturalName pick)

private theorem nominal (n : String) (args : List Ty) : Formatted n args (.named n args) := by
  left
  cases args <;> simp [applied,Ty.spelling,Ty.spell] <;> rfl

private theorem formatted (h : Scope scope) (regular : name ≠ "array") (run : scope.resolveApp [] name ts = .ok t) : Formatted name ts t := by
  rcases scope with ⟨aliases,rs,hosts⟩
  have empty : aliases = ∅ := h.1
  subst aliases
  simp only [TypeScope.resolveApp,List.isEmpty_nil,if_true,List.lookup_nil,Std.HashMap.getElem?_empty,pure_bind,h.no_packet] at run
  split at run
  · cases ts <;> cases run
    left; rw [Ty.spelling,Ty.spell]; rfl
  cases lookup : TypeExpr.builtinAtom name <;> simp only [lookup] at run
  case some v =>
    cases ts <;> cases run
    exact .inl (builtin lookup)
  simp only [beq_iff_eq,regular,↓reduceIte,pure_bind] at run
  split at run
  · rename_i make known
    split at run <;> try contradiction
    rename_i x
    cases run
    unfold TypeExpr.builtinUnary at known
    split at known <;> cases known
    all_goals first
      | (left; simp [Ty.spelling,Ty.spell,applied,String.intercalate] <;> rfl)
      | exact nominal ..
      | skip
    cases x <;> first
      | (left; change (Ty.slice _).spelling = _; rw [Ty.spelling,Ty.spell]; rfl)
      | skip
    rename_i host
    cases host
    case slice _ => left; change (Ty.slice _).spelling = _; rw [Ty.spelling,Ty.spell]; rfl
    all_goals right; refine ⟨_,rfl,rfl,?_⟩
    all_goals change (Ty.host _).spelling = "slice." ++ (Ty.host _).spelling; simp only [Ty.spelling,Ty.spell]; rfl
  repeat' first | (cases Except.ok.inj run; exact nominal ..) | (obtain ⟨_,_,run⟩ := Result.bind_ok run) | split at run | contradiction

private theorem dotted {s : String} (ok : Token s) :
    Token ("slice." ++ s) ∧ Application ("slice." ++ s) "slice" [s] := by
  have t : Token ("slice." ++ s) := by
    constructor
    · intro eq; cases eq
    · change Tight ("slice.".toList ++ s.toList)
      have first : ∀ c ∈ "slice.".toList, c.isWhitespace = false := by decide
      intro c m
      rcases List.mem_append.mp m with h|h
      · exact first c h
      · exact ok.tight c h
    · repeat' first | exact ok.balanced | (refine Part.step (.other (by decide) (by decide) (by decide)) ?_)
  exact ⟨t,by unfold Application; rw [strip_eq t.tight]; exact .slice⟩

private theorem ordinary {es ts} (valid : Scope scope) (fields : Each (Meaning (scope.resolveApp [])) es ts)
    (found : TypeScope.resolveApp scope [] n ts = .ok t) : TypeExpr.packed? n es = none := by
  by_cases bytes : (n == "bytes" || n == "mutbytes") = true
  · have options : n = "bytes" ∨ n = "mutbytes" := by simpa using bytes
    have empty : ts = [] := by
      rcases options with rfl | rfl <;> cases ts <;> try rfl
      all_goals simp only [TypeScope.resolveApp,List.isEmpty_nil,if_true,List.lookup_nil,pure_bind,valid.no_packet] at found
      all_goals split at found <;> contradiction
    subst ts; cases fields; simp [TypeExpr.packed?,bytes]
  simp [TypeExpr.packed?,bytes,guard]

theorem Printed.app (h : Scope scope) (head : Header.Symbol n) (kind : Regular n (ts.map Ty.spelling))
    (all_ : ∀ y ∈ ts, Printed scope y) (found : scope.resolveApp [] n ts = .ok t) :
    Printed scope t := by
  have labels : ∀ s ∈ ts.map Ty.spelling, Token s := by
    intro _ m
    obtain ⟨y,hit,rfl⟩ := List.mem_map.mp m
    exact (all_ y hit).token
  have both : Token t.spelling ∧ Application t.spelling n (ts.map Ty.spelling) := by
    rcases formatted h kind.1 found with standard|⟨x,rfl,rfl,shape⟩
    · rw [standard]
      exact ⟨Token.applied (Token.symbol head) labels,symbol_application head labels⟩
    rw [shape]
    exact dotted (all_ x List.mem_cons_self).token
  obtain ⟨_,terms,meanings⟩ := components all_
  exact ⟨both.1,_,.named both.2 kind terms,.app (ordinary h meanings found) meanings found⟩

private theorem printedPrefix (item : Printed scope t) (read : scope.resolveApp [] "array" [t] = .ok ty) :
    Printed scope ty := by
  obtain ⟨_,n,e,rfl,rfl⟩ := prefix_lookup.mp read
  let args := [(Ty.array n e).spelling,"prefix"]
  have shape : (Ty.arrayPrefix n e).spelling = applied "array" args := by
    simp [args,Ty.spelling,Ty.spell,applied,String.intercalate,String.intercalate.go,String.append_assoc] <;> rfl
  have tokens : ∀ s ∈ args, Token s := by simpa [args] using And.intro item.token (Token.name prefixName)
  constructor <;> rw [shape]
  · exact Token.applied (.name (by decide)) tokens
  obtain ⟨_,form,meaning⟩ := item.means
  exact ⟨_,.arrayPrefix (application (by decide) tokens) form,.app rfl (.cons meaning .nil) read⟩

private theorem roundtrip (ok : Scope scope) (f : Form src expr) :
    ∀ {t}, Meaning (scope.resolveApp []) expr t → Printed scope t := by
  refine f.induct (P := fun _ e => ∀ {u}, Meaning (scope.resolveApp []) e u → Printed scope u) ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _ _ positive ih t h
    cases h with | array el => exact (ih el).array positive
  · intro _ _ _ _ ih t h
    cases h with
    | packed bad => contradiction
    | app _ fields lookup =>
      cases fields with | cons item rest =>
        cases rest
        exact printedPrefix (ih item) lookup
  · intro _ _ _ _ valid t h
    cases h
    exact Printed.integer ok (Arithmetic.parseRange_representable ((Arithmetic.parseRange_iff ..).mpr valid))
  · intro _ _ _ _ named kind sub t h
    cases h with
    | packed hit => exact Printed.packed _ _ _ (canonical_field hit)
    | app _ labels run =>
      apply Printed.app ok (Head.name named) _ _ run
      · refine ⟨kind.1,fun eq => ?_⟩
        rw [kind.2 eq] at sub
        cases sub; cases labels; rfl
      intro y m
      obtain ⟨e,hit,repr⟩ := labels.right m
      obtain ⟨_,_,derive⟩ := sub.right hit
      exact derive repr

theorem printed_of_resolve (ok : Scope scope) (found : scope.resolve [] src = .ok t) : Printed scope t := by
  obtain ⟨_,syntax_,meaning⟩ := (resolve_iff _).mp found
  exact roundtrip ok syntax_ meaning

theorem readback (ok : parseTy [] src = .ok t) : parseTy [] t.spelling = .ok t :=
  (printed_of_resolve .default ok).read

end ViveProofs.CoreSyntax.Types.Rendering
