-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Sites.Path
import ViveProofs.Diagnostics.Sites.Placement
import ViveProofs.Diagnostics.Sites.Loans

/-! VC-018. Locate an allocated instruction in the source stream
    of the resolver. The steps retain the original checked operation,
    insert field transfers at it, or end a loan on an outgoing edge. -/
namespace ViveProofs.Diagnostics.Sites
open Vive.Core Check

variable {o : Admission.Origin}

def Path.placedLine (s : Path o) (ins : Instr) (row : Line) :=
  Fields.placedLine s.prepared.places s.resolver.decl ins row

def Path.fromField (s : Path o) := Fields.Origin s.prepared.places o.scope s.resolver.decl s.code

def Path.loanPlan (s : Path o) := LoanLiveness.plan o.batch.callees o.batch.withoutErr s.placed.decl s.placed.code

def Path.release (s : Path o) := Loans.steps o.batch.callees o.batch.withoutErr s.placed.decl s.placed.code

/-- Route from the resolver's rows to an allocated position. The
    release path contains its parent step and the exact position of
    the inserted instruction within that step's release chain. -/
inductive Route (s : Path o) (idx : Nat) (item : Row) : Prop where
  | placed (where_ : s.fromField idx item)
  | lifetime (pc : Nat) (op : Op) (y n : Nat) (parent : Line)
      (opAt : s.placed.code[pc]? = some (.step op y n)) (rowAt : s.placed.decl.body[pc]? = some parent)
      (prior : s.fromField pc (pair (.step op y n) parent))
      (edge : At (view s.placed.code s.placed.decl.body) s.release pc idx item)
      (made : Loans.Release s.loanPlan parent.location item)

theorem elaborated (aligned : b.code.size = b.decl.body.size) (callee quiet) :
    let c := Admission.Body.elaborate callee quiet b
    c.code.size = c.decl.body.size ∧ ∀ (i : Nat) item, (view c.code c.decl.body)[i]? = some item →
      Loans.Origin callee quiet b.decl b.code i item := by
  unfold Admission.Body.elaborate
  by_cases skip : b.decl.nativeLeaf.isSome || b.decl.isMethod <;> simp only [skip,↓reduceIte]
  · exact ⟨aligned,fun _ _ seen => .original seen⟩
  · exact ⟨(Loans.elaborated aligned callee quiet).1,fun _ _ hit => Loans.atIndex aligned hit⟩

theorem Path.placedWidth (s : Path o) : s.placed.code.size = s.placed.decl.body.size :=
  (Fields.placed s.decoded.length s.prepared.places o.scope).1

theorem Path.candidateWidth (s : Path o) : s.candidate.code.size = s.candidate.decl.body.size :=
  (elaborated s.placedWidth _ _).1

theorem Path.route {idx : Nat} (s : Path o)
    (found : (view s.candidate.code s.candidate.decl.body)[idx]? = some item) : Route s idx item := by
  have origin := (elaborated s.placedWidth o.batch.callees o.batch.withoutErr).2 _ _ found
  cases origin with
  | original prior => exact .placed (Fields.atIndex s.decoded.length prior)
  | inserted pc op y n parent atOp line edge release =>
    exact .lifetime pc op y n parent atOp line (Fields.atIndex s.decoded.length (get atOp line)) edge release

def Allocated (o : Admission.Origin) (q : CheckedProc) (i : Nat) (ins : Instr) :=
  ∃ s : Path o, o.Frame q s.candidate ∧ ∃ prior line, s.candidate.code[i]? = some prior ∧
    q.decl.body[i]? = some line ∧ Route s i (pair prior line) ∧ ∃ r : ReadMap, r.instruction prior = ins

/-- Identify the raw declaration, the intermediate issue that produced
    the PC, and the operand read map supplied by final SSA allocation. -/
theorem issued {i : Nat} (accepted : o.Produces p concrete checked) (member : q ∈ checked.procs)
    (present : q.code[i]? = some ins) :
    Allocated o q i ins := by
  obtain ⟨s,frame⟩ := path accepted member present
  obtain ⟨read_,transferred⟩ := frame.reads i
  obtain ⟨orig,found,rfl⟩ := Option.map_eq_some'.mp (transferred.symm.trans present)
  have valid : i < s.candidate.decl.body.size := by rw [←s.candidateWidth]; exact (Array.getElem?_eq_some_iff.mp found).1
  have same := congrArg Proc.body frame.decl
  change q.decl.body = s.candidate.decl.body at same
  unfold Allocated
  rw [same]
  have row := getElem?_pos s.candidate.decl.body i valid
  exact ⟨s,frame,orig,_,found,row,s.route (get found row),read_,rfl⟩

def RecordedAt (s : Path o) (loc : String) :=
  loc = s.resolver.decl.location ∨ ∃ (pc : Nat) (line : Line) (op : Instr),
    s.resolver.decl.body[pc]? = some line ∧ s.code[pc]? = some op ∧ loc = line.location

private theorem fieldSite (s : Path o) (origin : s.fromField i item) : RecordedAt s item.2.location := by
  cases origin with
  | parameter op seen written =>
    rw [written]
    exact .inl rfl
  | instruction pc ins original atOp row address written =>
    refine .inr ⟨pc,original,ins,row,atOp,?_⟩
    rcases written with rfl|⟨op,rfl⟩ <;> rfl

theorem Route.where_ (r : Route s index item) : RecordedAt s item.2.location := by
  cases r with
  | placed made => exact fieldSite _ made
  | lifetime _ _ _ _ _ _ _ prior _ release =>
    rw [release.location]
    exact fieldSite _ prior

theorem location {i : Nat} (accepted : o.Produces p concrete checked) (member : q ∈ checked.procs)
    (present : q.code[i]? = some ins) :
    ∃ s : Path o, o.Frame q s.candidate ∧ ∃ row, q.decl.body[i]? = some row ∧ RecordedAt s row.location := by
  obtain ⟨s,frame,prior,line,_,read_,from_,_⟩ := issued accepted member present
  exact ⟨s,frame,line,read_,from_.where_⟩

end ViveProofs.Diagnostics.Sites
