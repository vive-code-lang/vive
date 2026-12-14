-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Forms
import ViveProofs.CoreSyntax.Composition.Partition
import ViveProofs.CoreSyntax.Comments.Text

/-! A composition has a module header or at least one declaration.
    Other intervals contain a Surface logical program, a physical form
    or Surface trivia. A pure Surface program retains its own profile. -/
namespace ViveProofs.CoreSyntax.Composition
open Grammar (Rules Closed Sentence)
open Ebnf (Reference)

def Trivia (path text : String) :=
  ∃ ts, Vive.Surface.lex path text 1 = .ok ts ∧ ts.toList.map (·.text) = ["<eof>"]

instance : Decidable (Trivia path text) := found _ _ (fun _ => inferInstance)

private abbrev Intervals (path : String) (decl : Part → Prop) (parts : List Part) :=
  ∀ p ∈ parts, decl p ∨ Trivia path p.text

def Contains (path : String) (decl : Part → Prop) (parts : List Part) :=
  Intervals path decl parts ∧ ∃ p ∈ parts, decl p

instance [DecidablePred decl] : Decidable (Contains path decl ps) := by unfold Contains; infer_instance

def MemberOf (sg : Rules) (path : String) (core : String → List String → Prop) (p : Part) :=
  core p.head p.tail ∨ Sentence sg "logical-program" path p.text .logical

def memberOf (c : Closed sg) (path : String) (valid : ∀ hd xs, Decidable (core hd xs)) :
    DecidablePred (MemberOf sg path core) := fun p =>
  letI := valid p.head p.tail
  letI := sentence c "logical-program" path p.text .logical
  inferInstanceAs (Decidable (_ ∨ _))

/-- Procedure-local loops survive declaration expansion. Derive them
    in their own interval, including inside a prepared namespace. -/
private def selects (rows : List String) :=
  rows.any fun row => (Vive.Surface.Frame.FamilyDirective.keyword? row.toSubstring.trimLeft).any
    (fun key => key == "for" || key == "expand")

/-- Each level consumes a closing row and derives every enclosed
    declaration. A static row can select no declarations. -/
private def Grouped (sg cg : Rules) (ctx : Context) (path : String) : Nat → String → List String → Prop
  | 0, hd, rest => Block sg cg ctx path hd rest
  | n+1, hd, rest => Block sg cg ctx path hd rest ∨
      (ctx.stage = .prepared ∧ rest.getLast? = some Vive.Source.Bodies.namespaceEnd ∧
        Sentence sg "namespace-header" path hd .mixed ∧
        Intervals path (MemberOf sg path (Grouped sg cg ctx path n)) (partition rest.dropLast)) ∨
      (selects rest ∧ Sentence sg "logical-declaration" path (printRows (hd::rest)) (.logical (some #[])))

private def grouped (c : Closed sg) (r : Reference md) (ctx : Context) (path : String) :
    (n : Nat) → (hd : String) → (rest : List String) → Decidable (Grouped sg r.rules ctx path n hd rest)
  | 0, hd, rest => block c r ctx path hd rest
  | n+1, hd, rest =>
    letI := block c r ctx path hd rest
    letI := sentence c "namespace-header" path hd .mixed
    letI := memberOf c path (grouped c r ctx path n)
    letI := sentence c "logical-declaration" path (printRows (hd::rest)) (.logical (some #[]))
    inferInstanceAs (Decidable (_ ∨ (_ ∧ _ ∧ _ ∧ _) ∨ (_ ∧ _)))

def Physical (sg cg : Rules) (ctx : Context) (path hd : String) (rest : List String) :=
  Grouped sg cg ctx path rest.length hd rest

def physical (c : Closed sg) (r : Reference md) (ctx : Context) (path hd rest) :
    Decidable (Physical sg r.rules ctx path hd rest) :=
  grouped c r ctx path rest.length hd rest

def Declaration (sg cg : Rules) (ctx : Context) (path : String) :=
  MemberOf sg path (Physical sg cg ctx path)

def declaration (c : Closed sg) (r : Reference md) (ctx : Context) (path : String) :
    DecidablePred (Declaration sg r.rules ctx path) := memberOf c path (physical c r ctx path)

/-- Partition only at a top-level module directive. An indented
    catalog entry belongs to its enclosing declaration. -/
def moduleParts (ps : List Part) :=
  match ps.findIdx? (fun p => (words false p.head).head? == some "module") with
  | none => (ps,[])
  | some i => (ps.take i,ps.drop i)

theorem moduleParts_covers (ps : List Part) : (moduleParts ps).1 ++ (moduleParts ps).2 = ps := by
  unfold moduleParts
  split <;> simp

def Cover (sg cg : Rules) (ctx : Context) (path : String) (ps : List Part) :=
  let decl := Declaration sg cg ctx path
  Contains path decl ps ∨
    match moduleParts ps with
    | (_,[]) => False
    | (pre,hd::rest) => Intervals path decl pre ∧ Sentence sg "module-header" path hd.text ∧
        Intervals path decl rest

def cover (c : Closed sg) (r : Reference md) (ctx : Context) (path : String) (ps : List Part) :
    Decidable (Cover sg r.rules ctx path ps) := by
  letI := declaration c r ctx path
  unfold Cover
  dsimp only
  split
  · infer_instance
  · rename_i pre hd rest _
    letI := sentence c "module-header" path hd.text .logical
    infer_instance

def Joined (sg cg : Rules) (path text : String) (ctx : Context := {}) :=
  Cover sg cg ctx path (partition (rows text))

def joined (c : Closed sg) (r : Reference md) (path text : String) (ctx : Context := {}) :
    Decidable (Joined sg r.rules path text ctx) := cover c r ctx path (partition (rows text))

theorem Joined.parts (h : Joined sg cg path text ctx) :
    ∃ ps, Cover sg cg ctx path ps ∧ ps.flatMap Part.source = rows text ∧ printRows (ps.flatMap Part.source) = text :=
  ⟨_,h,partition_rows _,reconstruct _⟩

/-- Slash comments can cross a declaration boundary. Read them once
    over the complete source before splitting it into intervals. -/
def Composed (sg cg : Rules) (path text : String) (ctx : Context) :=
  ∃ view, Vive.Source.Comments.read path text = .ok view ∧ Joined sg cg path view ctx

theorem Composed.parts (h : Composed sg cg path text ctx) :
    ∃ spans ps, Comments.Inventory text spans ∧ Cover sg cg ctx path ps ∧
      Comments.Render 0 spans text.toList (printRows (ps.flatMap Part.source)).toList := by
  obtain ⟨view,read,joined⟩ := h
  simp only [Vive.Source.Comments.read] at read
  split at read
  · cases read
  · obtain ⟨spans,inventory,render⟩ := Comments.render_iff.mp (Except.ok.inj read)
    obtain ⟨ps,cover,_,same⟩ := joined.parts
    exact ⟨spans,ps,inventory,cover,same.symm ▸ render⟩

def Program (sg cg : Rules) (path text : String) (ctx : Context := {}) :=
  Sentence sg "program" path text ∨ Composed sg cg path text ctx

end ViveProofs.CoreSyntax.Composition
