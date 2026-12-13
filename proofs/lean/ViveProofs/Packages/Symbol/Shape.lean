-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Types.Rendering.Numbers
import ViveProofs.Packages.Symbol.Tag

/-! A printed native type application has one head tag, its ordered
    child types, and a fixed number of trailing parameters. -/
namespace ViveProofs.Packages.Symbol.Encoding
open Vive.Core.Naming
open Vive.Core Vive.Compiler.Package CoreSyntax.Types.Rendering

structure Shape where
  tag : Tag
  children : List Ty := []
  parameters : List String := []

private def standard (name : String) (children : List Ty := []) (parameters : List String := []) : Shape :=
  ⟨.plain name,children,parameters⟩

def shape : Ty → Shape
  | .integer (.structural d) => if d == .octet then { tag := .escaped 'i' "" }
    else if d.unrestricted then standard d.rep.spelling
    else standard "range" [] [toString d.lo,toString d.hi,d.rep.spelling]
  | .integer (.fixed n r) => { tag := .escaped 'd' n, parameters := [r.spelling] }
  | .integer (.interval n lo hi) => { tag := .escaped 'r' n, parameters := [toString lo,toString hi] }
  | .host .text => standard "str"
  | .host (.slice .text) => standard "slice.str"
  | .host (.record n) => { tag := .escaped 'h' n }
  | .host (.slice (.record n)) => { tag := .escaped 's' n }
  | .var n => { tag := .escaped 'v' n }
  | .named n ts => ⟨.nominal n,ts,[]⟩
  | .boolean => standard "bool" | .fp p => standard p.spelling
  | .word => standard "word" | .octet => standard "u8" | .owner => standard "owner" | .span => standard "span"
  | .bytes => standard "bytes" | .mutbytes => standard "mutbytes"
  | .array n e => standard "array" [e] [toString n]
  | .arrayPrefix n e => standard "array" [.array n e] ["prefix"]
  | .view w e => standard (if w then "mutview" else "view") [e]
  | .cell e => standard "cell" [e] | .buf e => standard "buffer" [e]
  | .slots e => standard "slots" [e] | .compact e => standard "compact" [e]
  | .slice e => standard "slice" [e] | .ref e => standard "ref" [e]
  | .destinations e => standard "destinations" [e] | .destination e => standard "destination" [e]

  | .packedBytes w f => standard (if w then "mutbytes" else "bytes") [] [f.spelling]

private theorem rep (r : IntRep) : (Tag.plain r.spelling).Recognized := by
  cases r with | mk a b => cases a <;> cases b <;> decide

theorem recognized (t : Ty) : (shape t).tag.Recognized := by
  unfold shape
  split <;> try {dsimp only [standard,Tag.Recognized]; decide} <;> try {change Literal _; unfold Literal; decide}
  · split <;> try {dsimp; decide}
    split
    · exact rep _
    · change (Tag.plain "range").Recognized; decide
  · exact Tag.nominal_recognized _
  · rename_i p; cases p <;> decide
  · split <;> dsimp only [standard] <;> decide

  · split <;> dsimp only [standard] <;> decide

private def count (total : Nat) : Tag → Nat
  | .plain "bytes" | .plain "mutbytes" => total
  | .plain "array" => 1
  | .plain "range" => 3
  | .escaped 'd' _ => 1
  | .escaped 'r' _ => 2
  | _ => 0

private theorem nominal_count (n : String) : count total (.nominal n) = 0 := by
  unfold Tag.nominal
  split <;> try rfl
  rename_i h
  have a : n ≠ "array" := by rintro rfl; contradiction
  have b : n ≠ "range" := by rintro rfl; contradiction
  have c : n ≠ "bytes" := by rintro rfl; contradiction
  have d : n ≠ "mutbytes" := by rintro rfl; contradiction
  simp [count,a,b,c,d]

private theorem rep_count (r : IntRep) : count total (.plain r.spelling) = 0 := by
  cases r with | mk a b => cases a <;> cases b <;> rfl

private theorem number (t : Ty) : (shape t).parameters.length = count ((shape t).children.length + (shape t).parameters.length) (shape t).tag := by
  unfold shape
  split <;> try rfl
  · split <;> try rfl
    split <;> try rfl
    exact (rep_count _).symm
  · exact (nominal_count _).symm
  · rename_i p; cases p <;> rfl
  · split <;> rfl

  · split <;> rfl

theorem lengths (same : (shape t).tag = (shape u).tag)
    (arity : (shape t).children.length + (shape t).parameters.length =
      (shape u).children.length + (shape u).parameters.length) :
    (shape t).parameters.length = (shape u).parameters.length := by
  calc
    _ = count _ _ := number t
    _ = count _ _ := by rw [arity,same]
    _ = _ := (number u).symm

private def rebuild (s : Shape) : Ty :=
  let x := s.children.headD .word
  match s.tag with
  | .escaped 'n' n => .named n s.children
  | .escaped 'v' n => .var n
  | .escaped 'h' n => .host (.record n)
  | .escaped 's' n => .host (.slice (.record n))
  | .escaped 'd' n => .integer (.fixed n ((s.parameters[0]?.bind IntRep.ofName?).getD IntDomain.octet.rep))
  | .escaped 'r' n => .integer (.interval n ((s.parameters[0]?.bind String.toInt?).getD 0)
      ((s.parameters[1]?.bind String.toInt?).getD 0))
  | .escaped .. => .integer (.structural .octet)
  | .plain n =>
    if literalTag n then .named n s.children else
    match n with
    | "range" => .integer (.structural {
        lo := (s.parameters[0]?.bind String.toInt?).getD 0
        hi := (s.parameters[1]?.bind String.toInt?).getD 0
        rep := (s.parameters[2]?.bind IntRep.ofName?).getD IntDomain.octet.rep })
    | "array" =>
      if s.parameters.headD "" = "prefix" then
        match x with | .array n e => .arrayPrefix n e | _ => .word
      else .array ((s.parameters[0]?.bind String.toNat?).getD 0) x
    | "bytes" => Ty.bytesOf false (s.parameters.head?.bind PackedFormat.parse?)
    | "mutbytes" => Ty.bytesOf true (s.parameters.head?.bind PackedFormat.parse?)
    | "view" => .view false x | "mutview" => .view true x
    | "cell" => .cell x | "buffer" => .buf x
    | "slots" => .slots x | "compact" => .compact x
    | "ref" => .ref x | "slice" => .slice x
    | "destinations" => .destinations x | "destination" => .destination x
    | "slice.str" => .host (.slice .text)
    | s => (TypeExpr.builtinAtom s).getD .word

private theorem recovers_rep (r : IntRep) : IntRep.ofName? r.spelling = some r := by
  cases r with | mk a b => cases a <;> cases b <;> rfl

private theorem unbounded (r : IntRep) (h : IntDomain.full r ≠ .octet) :
    rebuild (standard r.spelling) = .integer (.structural (.full r)) := by
  cases r with | mk a b => cases a <;> cases b <;> first | rfl | exact (h rfl).elim

section
attribute [local irreducible] PackedFormat.parse?
private theorem packedType (w : Bool) (f : PackedFormat) :
    rebuild (standard (if w then "mutbytes" else "bytes") [] [f.spelling]) = Ty.packedBytes w f := by
  have read (name : String) :
      rebuild (standard (if w then "mutbytes" else "bytes") [] [name]) =
        Ty.bytesOf w (PackedFormat.parse? name) := by cases w <;> rfl
  rw [read, ViveProofs.CoreSyntax.Types.Rendering.format_readback]
  rfl
end

private theorem recovers (t : Ty) : rebuild (shape t) = t := by
  unfold shape
  split <;> try rfl
  · rename_i d
    split
    · rename_i h; rw [eq_of_beq h]; rfl
    · rename_i h
      split
      · rename_i w
        rw [show d = .full d.rep from eq_of_beq w] at h ⊢
        exact unbounded _ (mt beq_of_eq h)
      · change Ty.integer (.structural {
            lo := ((toString d.lo).toInt?).getD 0
            hi := ((toString d.hi).toInt?).getD 0
            rep := (IntRep.ofName? d.rep.spelling).getD _ }) = _
        rw [Wire.parse_rendered,Wire.parse_rendered,recovers_rep]; rfl
  · rename_i n r
    change Ty.integer (.fixed n ((IntRep.ofName? r.spelling).getD _)) = _
    rw [recovers_rep]; rfl
  · rename_i n a b
    change Ty.integer (.interval n ((toString a).toInt?.getD 0) ((toString b).toInt?.getD 0)) = _
    rw [Wire.parse_rendered,Wire.parse_rendered]; rfl
  · unfold Tag.nominal
    split
    · rename_i h; simp [rebuild,h]
    · rfl
  · rename_i p; cases p <;> rfl
  · rename_i n e
    have numeral : toString n ≠ "prefix" := by
      intro h
      have := (Wire.Numeral.rendered n).digits 'p' (by rw [h]; decide)
      contradiction
    change (if toString n = "prefix" then _ else Ty.array (((toString n).toNat?).getD 0) e) = _
    rw [if_neg numeral]
    rw [(Wire.Numeral.rendered n).parse]; rfl
  · rename_i w e; cases w <;> rfl

  · exact packedType ..

theorem shape_unique (h : shape a = shape b) : a = b :=
  (recovers a).symm.trans ((congrArg rebuild h).trans (recovers b))

/-- A prefix label spells its dense array as a child of the same size. -/
noncomputable def weight (t : Ty) := 2 * sizeOf t + if t matches .arrayPrefix .. then 1 else 0

private theorem weight_mono (h : sizeOf u < sizeOf t) : weight u < weight t := by
  unfold weight
  split <;> split <;> omega

theorem smaller (m : u ∈ (shape t).children) : weight u < weight t := by
  unfold shape at m
  split at m <;> simp only [standard,List.not_mem_nil,List.mem_singleton] at m
  all_goals try {subst u; apply weight_mono; simp_wf <;> omega}
  · split at m <;> try contradiction
    split at m <;> contradiction
  · have := List.sizeOf_lt_of_mem m
    apply weight_mono
    simp_wf; omega
  · subst u; simp [weight]

def parts (t : Ty) := (shape t).children.map typeLabel ++ (shape t).parameters

open CoreSyntax.Types (applied)

theorem formula (t : Ty) : typeLabel t = applied (shape t).tag.label (parts t) := by
  unfold typeLabel parts shape
  split <;> try {rw [Ty.spell]; rfl}
  · rename_i d
    rw [Ty.spell]
    change (if d == .octet then symbolEscape 'i' "" else d.spelling) = _
    split <;> try rfl
    rw [IntDomain.spelling]
    split <;> rfl
  · simp [Ty.spell,symbolSpellings,Tag.label,applied,String.intercalate,String.intercalate.go,String.append_assoc] <;> rfl
  · rename_i n ts
    unfold Tag.nominal
    cases ts <;> rw [Ty.spell] <;> dsimp only [symbolSpellings]
    all_goals (try split) <;> simp [applied,Tag.label,typeLabel,symbolSpellings]

  · rename_i n e
    change _ = applied "array" [typeLabel (.array n e), "prefix"]
    simp [typeLabel, Ty.spell, applied, String.intercalate, String.intercalate.go, String.append_assoc] <;> rfl

theorem parameters (t : Ty) (m : x ∈ (shape t).parameters) : Token x := by
  unfold shape at m
  split at m <;> try contradiction
  · rename_i d
    split at m <;> try contradiction
    split at m <;> try contradiction
    simp only [standard,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact .signed (signed_rendered _)
    · exact .signed (signed_rendered _)
    · obtain ⟨a,b⟩ := (rep d.rep).atom
      exact Token.literal a b
  · rename_i n r
    cases List.mem_singleton.mp m
    exact Token.literal (rep r).atom.1 (rep r).atom.2
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> exact .signed (signed_rendered _)
  · cases List.mem_singleton.mp m
    exact .natural (natural_rendered _)
  · cases List.mem_singleton.mp m
    exact .name CoreSyntax.Types.prefixName
  · cases List.mem_singleton.mp m
    exact .symbol (format_name _)

end ViveProofs.Packages.Symbol.Encoding
