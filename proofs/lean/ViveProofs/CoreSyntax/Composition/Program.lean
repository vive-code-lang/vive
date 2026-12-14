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

/-- A complete declaration interval retains its first row in the
    expansion. Nested namespace bodies start on the next row. -/
structure Interval extends Part where
  line : Nat

def positioned (line : Nat) : List Part → List Interval
  | [] => []
  | p::ps => ⟨p,line⟩ :: positioned (line + p.source.length) ps

def intervals (xs : List String) (first := 1) := positioned first (partition xs)

theorem positioned_parts (line) (ps) : (positioned line ps).map Interval.toPart = ps := by
  induction ps generalizing line <;> simp [positioned, *]

theorem intervals_rows (xs : List String) (first := 1) :
    (intervals xs first).flatMap (fun p => p.source) = xs := by
  have := partition_rows xs
  rw [←positioned_parts first (partition xs)] at this
  simpa [intervals,List.flatMap_map] using this

theorem positioned_at (entry : (positioned line ps)[i]? = some p) :
    ps[i]? = some p.toPart ∧ p.line = line + offset ps i := by
  induction ps generalizing line i with
  | nil => simp [positioned] at entry
  | cons h t ih =>
    cases i with
    | zero => cases entry; simp [offset]
    | succ k =>
      have next := ih (line := line + h.source.length) (i := k) entry
      simpa [offset,Nat.add_assoc] using next

theorem Interval.window {p : Interval} {i : Nat} (entry : (intervals (rows text))[i]? = some p) :
    ((rows text).drop (p.line - 1)).take p.source.length = p.source := by
  obtain ⟨at_,line⟩ := positioned_at entry
  rw [line,Nat.add_comm,Nat.add_sub_cancel]
  exact Composition.window at_

private abbrev Intervals (path : String) (decl : Interval → Prop) (parts : List Interval) :=
  ∀ p ∈ parts, decl p ∨ Trivia path p.text

def Contains (path : String) (decl : Interval → Prop) (parts : List Interval) :=
  Intervals path decl parts ∧ ∃ p ∈ parts, decl p

instance [DecidablePred decl] : Decidable (Contains path decl ps) := by unfold Contains; infer_instance

def MemberOf (sg : Rules) (ctx : Context) (path : String) (core : Interval → Prop) (p : Interval) :=
  core p ∨ Sentence sg "logical-program" path p.text ctx.profile p.line

def memberOf (c : Closed sg) (ctx : Context) (path : String) (valid : DecidablePred core) :
    DecidablePred (MemberOf sg ctx path core) := fun p =>
  letI := valid p
  letI := sentence c "logical-program" path p.text ctx.profile p.line
  inferInstanceAs (Decidable (_ ∨ _))

/-- Procedure-local loops survive declaration expansion. Derive them
    in their own interval, including inside a prepared namespace. -/
private def selects (rows : List String) :=
  rows.any fun row => (Vive.Surface.Frame.FamilyDirective.keyword? row.toSubstring.trimLeft).any
    (fun key => key == "for" || key == "expand")

/-- Each level consumes a closing row and derives every enclosed
    declaration. A static row can select no declarations. -/
private def Grouped (sg cg : Rules) (ctx : Context) (path : String) : Nat → Interval → Prop
  | 0, p => Block sg cg ctx path p.head p.tail
  | n+1, p => Block sg cg ctx path p.head p.tail ∨
      (ctx.stage = .prepared ∧ p.tail.getLast? = some Vive.Source.Bodies.namespaceEnd ∧
        Sentence sg "namespace-header" path p.head .mixed ∧
        Intervals path (MemberOf sg ctx path (Grouped sg cg ctx path n)) (intervals p.tail.dropLast (p.line+1))) ∨
      (selects p.tail ∧ Sentence sg "logical-declaration" path p.text (.logical (some #[]) ctx.privateSites) p.line)

private def grouped (c : Closed sg) (r : Reference md) (ctx : Context) (path : String) :
    (n : Nat) → DecidablePred (Grouped sg r.rules ctx path n)
  | 0, p => block c r ctx path p.head p.tail
  | n+1, p =>
    letI := block c r ctx path p.head p.tail
    letI := sentence c "namespace-header" path p.head .mixed
    letI := memberOf c ctx path (grouped c r ctx path n)
    letI := sentence c "logical-declaration" path p.text (.logical (some #[]) ctx.privateSites) p.line
    inferInstanceAs (Decidable (_ ∨ (_ ∧ _ ∧ _ ∧ _) ∨ (_ ∧ _)))

def Physical (sg cg : Rules) (ctx : Context) (path : String) (p : Interval) :=
  Grouped sg cg ctx path p.tail.length p

def physical (c : Closed sg) (r : Reference md) (ctx : Context) (path p) :
    Decidable (Physical sg r.rules ctx path p) := grouped c r ctx path p.tail.length p

def Declaration (sg cg : Rules) (ctx : Context) (path : String) :=
  MemberOf sg ctx path (Physical sg cg ctx path)

def declaration (c : Closed sg) (r : Reference md) (ctx : Context) (path : String) :
    DecidablePred (Declaration sg r.rules ctx path) := memberOf c ctx path (physical c r ctx path)

/-- Partition only at a top-level module directive. An indented
    catalog entry belongs to its enclosing declaration. -/
def moduleParts (ps : List Interval) :=
  match ps.findIdx? (fun p => (words false p.head).head? == some "module") with
  | none => (ps,[])
  | some i => (ps.take i,ps.drop i)

theorem moduleParts_covers (ps : List Interval) : (moduleParts ps).1 ++ (moduleParts ps).2 = ps := by
  unfold moduleParts
  split <;> simp

def Cover (sg cg : Rules) (ctx : Context) (path : String) (ps : List Interval) :=
  let decl := Declaration sg cg ctx path
  Contains path decl ps ∨
    match moduleParts ps with
    | (_,[]) => False
    | (pre,hd::rest) => Intervals path decl pre ∧ Sentence sg "module-header" path hd.text ctx.profile hd.line ∧
        Intervals path decl rest

def cover (c : Closed sg) (r : Reference md) (ctx : Context) (path : String) (ps : List Interval) :
    Decidable (Cover sg r.rules ctx path ps) := by
  letI := declaration c r ctx path
  unfold Cover
  dsimp only
  split
  · infer_instance
  · rename_i pre hd rest _
    letI := sentence c "module-header" path hd.text ctx.profile hd.line
    infer_instance

def Joined (sg cg : Rules) (path text : String) (ctx : Context := {}) :=
  Cover sg cg ctx path (intervals (rows text))

def joined (c : Closed sg) (r : Reference md) (path text : String) (ctx : Context := {}) :
    Decidable (Joined sg r.rules path text ctx) := cover c r ctx path (intervals (rows text))

theorem Joined.parts (h : Joined sg cg path text ctx) :
    ∃ ps, Cover sg cg ctx path ps ∧ ps.flatMap (fun p => p.source) = rows text ∧
      printRows (ps.flatMap (fun p => p.source)) = text :=
  ⟨_,h,intervals_rows _,by rw [intervals_rows,original_text]⟩

/-- Slash comments can cross a declaration boundary. Read them once
    over the complete source before splitting it into intervals. -/
def Composed (sg cg : Rules) (path text : String) (ctx : Context) :=
  ∃ view, Vive.Source.Comments.read path text = .ok view ∧ Joined sg cg path view ctx

theorem Composed.parts (h : Composed sg cg path text ctx) :
    ∃ spans ps, Comments.Inventory text spans ∧ Cover sg cg ctx path ps ∧
      Comments.Render 0 spans text.toList (printRows (ps.flatMap (fun p => p.source))).toList := by
  obtain ⟨view,read,joined⟩ := h
  simp only [Vive.Source.Comments.read] at read
  split at read
  · cases read
  · obtain ⟨spans,inventory,render⟩ := Comments.render_iff.mp (Except.ok.inj read)
    obtain ⟨ps,cover,_,same⟩ := joined.parts
    exact ⟨spans,ps,inventory,cover,same.symm ▸ render⟩

def Program (sg cg : Rules) (path text : String) (ctx : Context := {}) :=
  Sentence sg "program" path text ctx.profile ∨ Composed sg cg path text ctx

end ViveProofs.CoreSyntax.Composition
