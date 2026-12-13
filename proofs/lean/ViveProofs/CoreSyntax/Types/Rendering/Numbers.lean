-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Types.Rendering.Arguments
import ViveProofs.CoreSyntax.Types.Resolve
import ViveProofs.Wire.Decimal

/-! Canonical type labels are complete lexical tokens. Array counts
    and bounded integer endpoints use canonical decimal numerals. -/
namespace ViveProofs.CoreSyntax.Types.Rendering
open Vive.Core

structure Printed (scope : TypeScope) (t : Ty) : Prop where
  token : Token t.spelling
  means : Denotes scope [] t.spelling t

theorem Printed.read (h : Printed scope t) : scope.resolve [] t.spelling = .ok t := (resolve_iff _).mpr h.means

theorem Printed.unique (h : Printed scope t) (k : Printed scope u) (same : t.spelling = u.spelling) : t = u :=
  Except.ok.inj (h.read.symm.trans (same ▸ k.read))

def Scope (s : TypeScope) := match s with
  | ⟨aliases,_,hosts⟩ => aliases = ∅ ∧ ∀ r : IntRep, ¬hosts.contains r.spelling

theorem Scope.default : Scope {} := by simp [Scope]

theorem Scope.no_packet (ok : Scope s) : s.packetInput? n ts = none := by
  rcases s with ⟨aliases,rs,hosts⟩
  have empty : aliases = ∅ := ok.1
  subst aliases
  unfold TypeScope.packetInput?
  simp only [guard]
  repeat' first | split | simp
  simp_all

private theorem numeric (h : Text.Digit c) : Literal c := by
  unfold Literal
  refine ⟨?_,?_,?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro bad
    simp only [Char.isWhitespace,Bool.or_eq_true,decide_eq_true_eq] at bad
    rcases bad with (((rfl|rfl)|rfl)|rfl) <;> unfold Text.Digit at h <;> contradiction
  all_goals rintro rfl; unfold Text.Digit at h; contradiction

theorem Token.natural (h : Text.Natural n v) : Token n :=
  .literal h.present fun c m => numeric (h.digits c m)

theorem Token.signed (h : Text.Signed n v) : Token n := by
  cases h with
  | plain m => exact .natural m
  | minus digits =>
    apply Token.literal
    · change (_ :: _) ≠ []; simp
    intro c m
    rcases List.mem_cons.mp m with rfl|hit
    · unfold Literal; decide
    · exact numeric (digits.digits c hit)

theorem natural_rendered (n : Nat) : Text.Natural (toString n) n :=
  (Text.toNat_iff _).mp (Wire.Numeral.rendered n).parse

theorem signed_rendered (n : Int) : Text.Signed (toString n) n := by
  cases n with
  | ofNat v => exact .plain (natural_rendered v)
  | negSucc v => exact .minus (natural_rendered (v+1))

private instance named (s : String) : Decidable (Header.Name s) := by
  unfold Header.Name Grammar.Lexical.Name Grammar.Lexical.Subsequent Grammar.Lexical.Initial
  split <;> infer_instance

theorem format_name (f : PackedFormat) : Header.Symbol f.spelling := by
  cases f with
  | packet key =>
    have valid := key.property
    simp only [PackedName.accept, Bool.and_eq_true] at valid
    exact Header.symbol_iff.mp valid.1.1.1
  | integer l => apply Or.inl; cases l <;> decide
  | floating p b => apply Or.inl; cases p <;> cases b <;> decide

private theorem format_regular (f : PackedFormat) : f.spelling ≠ "array" := by
  cases f with
  | packet key =>
    intro bad
    change key.val = "array" at bad
    have valid := key.property
    simp [PackedName.accept, bad] at valid
  | integer l => cases l <;> decide
  | floating p b => cases p <;> cases b <;> decide

theorem format_readback (f : PackedFormat) : PackedFormat.parse? f.spelling = some f := by
  cases f with
  | packet key => simp [PackedFormat.parse?, PackedFormat.spelling, key.property]
  | integer l =>
    have parsed : (ByteLayout.parse (PackedFormat.integer l).spelling).toOption = some l := by cases l <;> rfl
    simp only [PackedFormat.parse?, PackedName.accept, parsed, Option.isNone_some, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceDIte]
    cases l <;> rfl
  | floating p b =>
    have member : ["f32le","f32be","f64le","f64be"].contains (PackedFormat.floating p b).spelling = true := by
      cases p <;> cases b <;> rfl
    simp only [PackedFormat.parse?, PackedName.accept, member, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceDIte]
    cases p <;> cases b <;> rfl

private theorem scalar_readback (hit : PackedFormat.scalar? s = some f) :
    PackedFormat.scalar? f.spelling = some f := by
  unfold PackedFormat.scalar? at hit
  split at hit <;> try (cases hit; rfl)
  obtain ⟨l,_,rfl⟩ := Option.map_eq_some.mp hit
  cases l <;> rfl

theorem canonical_field (hit : TypeExpr.packed? n args = some fmt) :
    PackedFormat.scalar? fmt.2.spelling = some fmt.2 := by
  unfold TypeExpr.packed? at hit
  simp only [guard] at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  rename_i layout
  cases h : PackedFormat.scalar? layout <;> simp_all
  cases hit
  exact scalar_readback h

theorem Printed.packed (scope : TypeScope) (w : Bool) (f : PackedFormat) (valid : PackedFormat.scalar? f.spelling = some f) : Printed scope (.packedBytes w f) := by
  let name := if w then "mutbytes" else "bytes"
  have head : Header.Name name := by cases w <;> decide
  have regular : Regular name [f.spelling] := by cases w <;> simp [Regular,name]
  have args : ∀ x ∈ [f.spelling], Token x := by simp; exact .symbol (format_name f)
  have spell : (Ty.packedBytes w f).spelling = applied name [f.spelling] := by rw [Ty.spelling,Ty.spell]; rfl
  constructor <;> rw [spell]
  · exact Token.applied (Token.name head) args
  let unit := TypeExpr.app f.spelling []
  have format : TypeExpr.packed? name [unit] = some (w,f) := by
    cases w <;> simp [name,unit,TypeExpr.packed?,valid] <;> rfl
  exact ⟨_,.named (application head args) regular (.cons (.named (symbol_atom (format_name f)) ⟨format_regular f,fun _ => rfl⟩ .nil) .nil),
    Meaning.packed format⟩

private theorem arrayName : Header.Name "array" := by decide
private theorem rangeName : Header.Name "range" := by decide
private theorem repName (r : IntRep) : Header.Name r.spelling := by
  rcases r with ⟨s,w⟩
  cases s <;> cases w <;> decide

theorem Printed.array (h : Printed scope elem) (positive : n > 0) : Printed scope (.array n elem) := by
  have number := natural_rendered n
  let args := [elem.spelling,toString n]
  have shape : (Ty.array n elem).spelling = applied "array" args := by
    rw [Ty.spelling,Ty.spell]
    simp [applied,args,String.intercalate,String.intercalate.go,String.append_assoc] <;> rfl
  have parts_ : ∀ a ∈ args, Token a := by simpa [args] using And.intro h.token (Token.natural number)
  constructor <;> rw [shape]
  · exact Token.applied (.name arrayName) parts_
  obtain ⟨_,form,sem⟩ := h.means
  exact ⟨_,.array (application arrayName parts_) number positive form,.array sem⟩

private theorem full_label (r : IntRep) : (Ty.ofIntDomain (.full r)).spelling = r.spelling := by
  simp only [Ty.ofIntDomain]
  split
  · rename_i h
    have rep := congrArg IntDomain.rep (eq_of_beq h)
    change r = _ at rep
    rw [rep,Ty.spelling,Ty.spell]; rfl
  · simp [Ty.spelling,Ty.spell,IntType.spelling,IntDomain.spelling,IntDomain.unrestricted,IntDomain.full]

private theorem full_lookup (r : IntRep) : TypeExpr.builtinAtom r.spelling = some (Ty.ofIntDomain (.full r)) := by
  rcases r with ⟨s,w⟩
  cases s <;> cases w <;> decide

private theorem full (scope : TypeScope) (ok : Scope scope) (r : IntRep) : Printed scope (.ofIntDomain (.full r)) := by
  constructor <;> rw [full_label]
  · exact Token.name (repName r)
  refine ⟨_,simple (repName r) ?_,.app (by unfold TypeExpr.packed?; cases (r.spelling == "bytes" || r.spelling == "mutbytes") <;> rfl) .nil ?_⟩
  · rcases r with ⟨s,w⟩
    cases s <;> cases w <;> decide
  rcases scope with ⟨aliases,rs,hosts⟩
  have no := ok.2 r
  simp only [TypeScope.resolveApp,List.isEmpty_nil,if_true,List.map_nil,List.lookup_nil,no,full_lookup,ok.no_packet]
  rfl

private theorem bounded (d : IntDomain) (h : ¬ d.unrestricted) :
    (Ty.ofIntDomain d).spelling = applied "range" [toString d.lo,toString d.hi,d.rep.spelling] := by
  have byte : d ≠ .octet := by rintro rfl; exact h (by decide)
  rw [Ty.ofIntDomain,if_neg (mt eq_of_beq byte),Ty.spelling,Ty.spell]
  change d.spelling = _
  rw [IntDomain.spelling,if_neg h]
  simp [applied,String.intercalate,String.intercalate.go,String.append_assoc] <;> rfl

theorem Printed.integer (ok : Scope scope) (valid : Arithmetic.Representable d) : Printed scope (.ofIntDomain d) := by
  by_cases wide : d.unrestricted
  · rw [show d = .full d.rep from eq_of_beq wide]
    exact full scope ok d.rep
  have l := signed_rendered d.lo
  have r := signed_rendered d.hi
  have name := repName d.rep
  let args := [toString d.lo,toString d.hi,d.rep.spelling]
  have each : ∀ a ∈ args, Token a := by simp [args,Token.signed l,Token.signed r, Token.name name]
  constructor <;> rw [bounded d wide]
  · exact Token.applied (.name rangeName) each
  exact ⟨_,.range (application rangeName each) ⟨l,r,valid,rfl⟩,.integer⟩

end ViveProofs.CoreSyntax.Types.Rendering
