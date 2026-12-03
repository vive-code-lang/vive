-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Frames.Dispatch
import ViveProofs.Parser.Frames.Pending
import ViveProofs.Parser.Declarations.Module
import ViveProofs.Grammar.Lexer.ParserInput
import ViveProofs.Grammar.Lexer.Programs

/-! A braced frame module reads a qualified name followed by the
    declaration batches in source order until the final marker. -/
namespace ViveProofs.Parser.Frames
open Vive.Surface (Token Cursor Parse peek lexFrame)
open Vive.Surface.Frame (Pending Entry readEntries readDeclarations moduleUnit readModule)
open scoped Vive.Surface.Pass.Recursion
open Declarations (Terminated Series except_bind_ok)
open Entries (Batch entries_iff add_append)

def initial (file : Option String) (ordinary : Bool) : Pending := {unit := {file},ordinary}

abbrev Batches (file : Option String) (ordinary : Bool) :=
  Series (fun s => (token s).text ≠ "<eof>") (Batch file ordinary)

def Section (file : Option String) (ordinary : Bool) (s : Cursor) (out : Pending) (t : Cursor) :=
  ∃ groups, Batches file ordinary s groups t ∧ (initial file ordinary).addEntries groups.flatten = out

private def step (file : Option String) (ordinary : Bool) (p : Pending) : Parse (ForInStep Pending) := do
  if (← peek).text != "<eof>" then return .yield (p.addEntries (← readEntries file ordinary))
  return .done p

private theorem done : Reads (step file ordinary p) s (.done q) t ↔ (token s).text = "<eof>" ∧ p = q ∧ s = t := by
  simp [step,reads_ite,and_assoc,exists_and_left]

private theorem more (ok : Terminated s.tokens) :
    Reads (step file ordinary p) s (.yield q) t ↔ (token s).text ≠ "<eof>" ∧
      ∃ batch, Batch file ordinary s batch t ∧ p.addEntries batch = q := by
  simp [step,reads_ite,and_assoc,exists_and_left,entries_iff ok]

private theorem groups (h : Steps (fun p => Reads (step file ordinary p)) before s after t) (ok : Terminated s.tokens) :
    ∃ xs, Batches file ordinary s xs t ∧ before.addEntries xs.flatten = after := by
  induction h with
  | done stop =>
    obtain ⟨end_,rfl,rfl⟩ := done.mp stop
    exact ⟨[],.stop (by simp [end_]),rfl⟩
  | more next _ ih =>
    obtain ⟨go,b,entry,rfl⟩ := (more ok).mp next
    obtain ⟨tail,rest,out⟩ := ih (entry.span.tokens.symm ▸ ok)
    exact ⟨b :: tail,.next go entry rest,by simpa [add_append] using out⟩

private theorem Batches.steps (h : Batches file ordinary s xs t) (ok : Terminated s.tokens) (p : Pending) :
    Steps (fun q => Reads (step file ordinary q)) p s (p.addEntries xs.flatten) t := by
  induction h generalizing p with
  | stop end_ => exact .done (done.mpr ⟨by simpa using end_,rfl,rfl⟩)
  | next go entry _ ih =>
    rw [List.flatten_cons,add_append]
    exact .more ((more ok).mpr ⟨go,_,entry,rfl⟩) (ih (entry.span.tokens.symm ▸ ok) _)

theorem section_iff (ok : Terminated s.tokens) :
    Reads (readDeclarations file ordinary) s out t ↔ Section file ordinary s out t := by
  change Reads (forIn Lean.Loop.mk (initial file ordinary) (fun _ => step file ordinary) >>= pure) s out t ↔ _
  rw [bind_pure,forIn_iff]
  exact ⟨fun h => groups h ok, fun ⟨_,h,e⟩ => e ▸ h.steps ok _⟩

theorem Section.span (h : Section file ordinary s out t) : Span s t := by
  obtain ⟨_,rows,_⟩ := h
  exact rows.span (fun b => b.span)

theorem Section.eof (h : Section file ordinary s out t) : (token t).text = "<eof>" := by
  obtain ⟨_,rows,_⟩ := h
  simpa using rows.end_

theorem Section.metadata (h : Section file ordinary s out t) :
    out.unit.file = file ∧ out.ordinary = ordinary ∧ out.sourceModule = none := by
  obtain ⟨groups,_,rfl⟩ := h
  exact Entries.files (initial file ordinary) groups.flatten

def ordinary (s : Cursor) := (token s).text != "frame"
def moduleStart (s : Cursor) := if ordinary s then s else advance s

theorem moduleStart_span : Span s (moduleStart s) := by
  unfold moduleStart
  split
  · exact .refl
  · exact .advance

def Module (file : Option String) (s : Cursor) (name : String) (out : Pending) (t : Cursor) :=
  let first := moduleStart s
  (token first).text = "module" ∧ ∃ n u, Path (advance first) n u ∧ n.text = name ∧
    (token u).text = ";" ∧ Section file (ordinary s) (advance u) out t

private theorem expanded : Reads (moduleUnit file) s (name,out) t ↔
    (token (moduleStart s)).text = "module" ∧ ∃ n u, Path (advance (moduleStart s)) n u ∧
    (token u).text = ";" ∧ Reads (readDeclarations file (ordinary s)) (advance u) out t ∧ n.text = name := by
  by_cases frame : (token s).text = "frame"
  · simp [moduleUnit,moduleStart,ordinary,frame,accept_bind,reference_iff,and_assoc,exists_and_left]
  have yes : ordinary s = true := by simp [ordinary,frame]
  simp [moduleUnit,moduleStart,yes,frame,accept_bind,reference_iff,and_assoc,exists_and_left]

theorem module_iff (ok : Terminated s.tokens) : Reads (moduleUnit file) s (name,out) t ↔ Module file s name out t := by
  rw [expanded]
  unfold Module
  refine and_congr_right fun _ => exists_congr fun n => exists_congr fun u => and_congr_right fun path => ?_
  have span : Span s (advance u) := ((moduleStart_span.trans .advance).trans path.span.1).trans .advance
  rw [section_iff (span.tokens.symm ▸ ok)]
  simp only [and_assoc,and_comm,and_left_comm]

theorem Module.span (h : Module file s n out t) : Span s t := by
  obtain ⟨_,_,_,path,_,_,rows⟩ := h
  exact (((moduleStart_span.trans .advance).trans path.span.1).trans .advance).trans rows.span

def MixedInput (path text : String) (ts : Array Token) :=
  Grammar.Lexer.Scan true path (.atPosition 1 1) text.toList (.ok ts.toList)

theorem MixedInput.terminated (h : MixedInput path text ts) : Terminated ts := by
  have scanned := Grammar.Lexer.lexMixed_ok_iff.mpr h
  exact ⟨Grammar.Lexer.lexMixed_back scanned,fun at_ => Grammar.Lexer.lexMixed_eof_iff scanned at_⟩

def Document (path text : String) (file : Option String) (name : String) (places : Pending) :=
  ∃ ts t, MixedInput path text ts ∧ Module file {path,tokens := ts} name places t

theorem readModule_iff : readModule path text file = .ok (n,out) ↔ Document path text file n out := by
  simp only [readModule,except_bind_ok,lexFrame,Grammar.Lexer.lexMixed_ok_iff,Prod.exists,finish_iff,
    pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨ts,scan,_,_,t,run,rfl,rfl⟩
    exact ⟨ts,t,scan,(module_iff (s := {path,tokens := ts}) (MixedInput.terminated (path := path) (text := text) scan)).mp run⟩
  · rintro ⟨ts,t,scan,read⟩
    exact ⟨ts,scan,_,_,t,(module_iff scan.terminated).mpr read,rfl,rfl⟩

theorem Document.unique (h : Document path text file n p) (k : Document path text file m q) : n = m ∧ p = q := by
  exact Prod.mk.inj (Except.ok.inj ((readModule_iff.mpr h).symm.trans (readModule_iff.mpr k)))

end ViveProofs.Parser.Frames
