-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Shape
import Vive.Compiler.Correspondence.Lexical.Checks

/-! Turn a row of scalar domains into facts about its symbolic lanes.
    Proving one admissible row suffices for an aggregate value.
    Excluding every row proves a domain refusal. -/
namespace Vive.Compiler.Correspondence.Lexical
abbrev Terms := Packet Term
abbrev Terms.eval (v : Inputs) (ts : Terms) := ts.map (Term.eval v)

def Decision.either {a b : Inputs → Prop} (l : Option (Decision f a)) (r : Option (Decision f b)) :
    Option (Decision f (fun v => a v ∨ b v)) :=
  match l, r with
  | some ⟨true,h⟩, _ => some ⟨true,fun v hv => by simp [h v hv]⟩
  | _, some ⟨true,h⟩ => some ⟨true,fun v hv => by simp [h v hv]⟩
  | some ⟨false,h⟩, some ⟨false,p⟩ => some ⟨false,fun v hv => by simp [h v hv,p v hv]⟩
  | _, _ => none

def Row.tests : Row → Terms → Tests
  | d::ds,t::ts => d.tests t ++ tests ds ts
  | _,_ => []

theorem Row.assume {r : Row} {ts : Terms} (ok : r.holds (ts.eval v)) : (r.tests ts).hold v := by
  induction r generalizing ts with
  | nil => simp [tests,Tests.hold]
  | cons d ds ih =>
    cases ts with
    | nil => cases ok
    | cons t ts =>
      intro w h
      exact (List.mem_append.mp h).elim ((Domain.tests_iff ..).mpr ok.1 w) (ih ok.2 w)

def Row.check? (f : Facts) : (row : Row) → (ts : Terms) →
    Option (Decision f fun v => row.holds (ts.eval v))
  | [],[] => some ⟨true,fun _ _ => by simp [Row.holds]⟩
  | d::ds,t::ts => Decision.both (within? f t d) (Row.check? f ds ts)
  | [],_::_ => some ⟨false,fun _ _ => by simp [Row.holds]⟩
  | _::_,[] => some ⟨false,fun _ _ => by simp [Row.holds]⟩

private def among (f : Facts) (ts : Terms) : (xs : List Row) →
    Option (Decision f fun v => ∃ r ∈ xs, r.holds (ts.eval v))
  | [] => some ⟨false,fun _ _ => by simp⟩
  | x::xs => (Decision.either (Row.check? f x ts) (among f ts xs)).map fun d => d.iff fun _ => by simp

def Shape.admits? (f : Facts) (s : Shape) (ts : Terms) :
    Option (Decision f fun v => s.contains (ts.eval v)) := do
  if let some decision := among f ts s.rows then return decision
  -- A sum of nullary cases can be checked by its tag range alone.
  match ts with
  | [x] =>
    let r := Limits.infer f x
    if h : r.hi < s.rows.length ∧ ∀ n ∈ List.range s.rows.length, s.contains [n.toUInt64] then
      return ⟨true,fun v hv => by
        have := r.valid hv
        have mem := h.2 (x.eval v).toNat (by simp; omega)
        simpa using mem⟩
    none
  | _ => none

end Vive.Compiler.Correspondence.Lexical
