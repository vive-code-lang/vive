-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.RecordSyntax
import Vive.Core.StorageProvider
import ViveProofs.Text.Prefix

/-! Optional prefixes consume their entire fixed shape. When a
    shape is absent the next clause starts at the same source word. -/
namespace ViveProofs.CoreSyntax.Physical.Nominal
open Vive.Source (RecordMembers)

inductive Mark (spell : α → List String) : List String → Option α → List String → Prop
  | yes (x : α) (tail : List String) : Mark spell (spell x ++ tail) (some x) tail
  | no (absent : ∀ x tail, words ≠ spell x ++ tail) : Mark spell words none words

def writeMark (spell : α → List String) : Option α → List String
  | some x => spell x
  | none => []

theorem Mark.words (h : Mark spell input x tail) : input = writeMark spell x ++ tail := by
  cases h <;> rfl

def peerWords (file : String) := ["open","in",file]

def Sibling (file : String) := file.endsWith ".vive" && Vive.Identifier.valid (file.dropRight 5) true

inductive Peer : List String → Option String → List String → Prop where
  | permit (h : Sibling file) : Peer ("open" :: "in" :: file :: rest) (some file) rest
  | plain (absent : ∀ file rest, Sibling file → words ≠ "open" :: "in" :: file :: rest) : Peer words none words

theorem Peer.words (h : Peer src x rest) : src = writeMark peerWords x ++ rest := by
  cases h <;> rfl

theorem peer_iff : RecordMembers.peerFile words = (file,rest) ↔ Peer words file rest := by
  constructor
  · intro h
    unfold RecordMembers.peerFile at h
    split at h
    · split at h
      · cases h; exact .permit (by assumption)
      · cases h
        refine .plain ?_
        intro file tail ok same
        cases same
        contradiction
    · cases h; exact .plain (fun file tail _ => by apply_assumption)
  · intro h
    cases h with
    | permit valid => simp [RecordMembers.peerFile,show Vive.Source.peerFilename _ from valid]
    | plain absent =>
      unfold RecordMembers.peerFile
      split
      · split
        · exact (absent _ _ (by assumption) rfl).elim
        · rfl
      · rfl

open Vive.Core.StorageProvider (worker? target clobbersFP)

def disposal (binding : String) :=
  ["dispose"] ++ (if clobbersFP binding then ["clobbers_fp"] else []) ++
    match worker? binding with
    | none => ["c",target binding]
    | some n => ["via",n]

@[simp] theorem fp_mark (n : String) : clobbersFP ("fp:" ++ n) := by
  exact (Text.startsWith_iff ..).mpr ⟨n.data,rfl⟩

@[simp] theorem fp_target (n : String) : target ("fp:" ++ n) = n := by
  simp only [target,fp_mark,↓reduceIte]
  apply String.ext
  rw [Text.drop_eq,String.data_append]
  rfl

@[simp] theorem via_plain (n : String) : clobbersFP ("via:" ++ n) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨rest,bad⟩ := (Text.startsWith_iff ..).mp h
  change ("via:" ++ n).data = "fp:".data ++ rest at bad
  rw [String.data_append] at bad
  exact (by decide : ('v' : Char) ≠ 'f') (List.cons.inj bad).1

private theorem via_name (n : String) : ("via:" ++ n).startsWith "via:" :=
  (Text.startsWith_iff ..).mpr ⟨n.data,rfl⟩

private theorem via_tail (n : String) : ("via:" ++ n).drop 4 = n := by
  apply String.ext
  rw [Text.drop_eq,String.data_append]
  rfl

@[simp] theorem worker_via (n : String) : worker? ("via:" ++ n) = some n := by
  simp [worker?,target,via_name,via_tail]

@[simp] theorem worker_fp_via (n : String) : worker? ("fp:" ++ ("via:" ++ n)) = some n := by
  simp only [worker?,fp_target,via_name,↓reduceIte,via_tail]

theorem plain (h : RecordMembers.cDisposer n) :
    clobbersFP n = false ∧ target n = n ∧ worker? n = none ∧ worker? ("fp:" ++ n) = none := by
  simp only [RecordMembers.cDisposer,Bool.not_eq_true',Bool.or_eq_false_iff] at h
  have unmarked : clobbersFP n = false := h.2
  have untouched : target n = n := by simp [target,unmarked]
  simp [untouched,unmarked,worker?,h.1]

inductive Disposal : List String → Option String → List String → Prop where
  | external (valid : RecordMembers.cDisposer symbol) :
      Disposal ("dispose" :: "c" :: symbol :: tail) (some symbol) tail
  | via (valid : Vive.SourceSlots.symbol n) :
      Disposal ("dispose" :: "via" :: n :: tail) (some ("via:" ++ n)) tail
  | externalFP (valid : RecordMembers.cDisposer symbol) :
      Disposal ("dispose" :: "clobbers_fp" :: "c" :: symbol :: tail) (some ("fp:" ++ symbol)) tail
  | viaFP (valid : Vive.SourceSlots.symbol n) :
      Disposal ("dispose" :: "clobbers_fp" :: "via" :: n :: tail) (some ("fp:" ++ ("via:" ++ n))) tail
  | absent (noC : ∀ s tail, RecordMembers.cDisposer s → words ≠ "dispose" :: "c" :: s :: tail)
      (noVia : ∀ n tail, Vive.SourceSlots.symbol n → words ≠ "dispose" :: "via" :: n :: tail)
      (noCFP : ∀ s tail, RecordMembers.cDisposer s → words ≠ "dispose" :: "clobbers_fp" :: "c" :: s :: tail)
      (noViaFP : ∀ n tail, Vive.SourceSlots.symbol n → words ≠ "dispose" :: "clobbers_fp" :: "via" :: n :: tail) :
      Disposal words none words

theorem Disposal.words (h : Disposal input s tail) : input = writeMark disposal s ++ tail := by
  cases h with
  | external valid | externalFP valid => simp [writeMark,disposal,plain valid]
  | via | viaFP => simp [writeMark,disposal]
  | absent => rfl

def alignment (n : String) := ["align",n]
def allocation (pair : String × String) := ["allocator","c",pair.1,pair.2]
def reprC (flag : Bool) := if flag then ["repr","C"] else []

inductive Representation : List String → Bool → List String → Prop
  | present : Representation ("repr" :: "C" :: tail) true tail
  | absent (plain : ∀ tail, words ≠ "repr" :: "C" :: tail) : Representation words false words

theorem Representation.words (h : Representation input v tail) : input = reprC v ++ tail := by
  cases h <;> rfl

theorem repr_iff : RecordMembers.representation words = (v,tail) ↔ Representation words v tail := by
  constructor
  · unfold RecordMembers.representation
    split
    · rintro ⟨⟩; exact .present
    · rintro ⟨⟩; exact .absent (by assumption)
  · intro h
    cases h with
    | present => rfl
    | absent plain => unfold RecordMembers.representation; split <;> simp_all

theorem dispose_iff : RecordMembers.dispose words = (n,tail) ↔ Disposal words n tail := by
  constructor
  · unfold RecordMembers.dispose
    split
    · split
      · rintro ⟨⟩; exact .external (by assumption)
      · rintro ⟨⟩; apply Disposal.absent <;> intro n tail valid same <;> simp_all
    · dsimp only [id]
      split
      · rintro ⟨⟩; exact .via (by assumption)
      · rintro ⟨⟩; apply Disposal.absent <;> intro n tail valid same <;> simp_all
    · split
      · rintro ⟨⟩; exact .externalFP (by assumption)
      · rintro ⟨⟩; apply Disposal.absent <;> intro n tail valid same <;> simp_all
    · dsimp only [id]
      split
      · rintro ⟨⟩; exact .viaFP (by assumption)
      · rintro ⟨⟩; apply Disposal.absent <;> intro n tail valid same <;> simp_all
    · rintro ⟨⟩; apply Disposal.absent <;> intro n tail _ <;> apply_assumption
  · intro h
    cases h with
    | external valid | via valid | externalFP valid | viaFP valid => simp [RecordMembers.dispose,valid]
    | absent noC noVia noCFP noViaFP =>
      unfold RecordMembers.dispose
      split
      · split
        · exact (noC _ _ (by assumption) rfl).elim
        · rfl
      · dsimp only [id]
        split
        · exact (noVia _ _ (by assumption) rfl).elim
        · rfl
      · split
        · exact (noCFP _ _ (by assumption) rfl).elim
        · rfl
      · dsimp only [id]
        split
        · exact (noViaFP _ _ (by assumption) rfl).elim
        · rfl
      · rfl

theorem align_iff : RecordMembers.align words = (n,tail) ↔ Mark alignment words n tail := by
  constructor
  · intro h
    unfold RecordMembers.align at h
    split at h
    · cases h; exact .yes _ _
    · cases h; exact .no (by assumption)
  · intro h
    cases h with
    | yes => rfl
    | no absent => unfold RecordMembers.align; split <;> simp_all [alignment]

theorem allocate_iff : RecordMembers.allocate words = (p,tail) ↔ Mark allocation words p tail := by
  constructor
  · intro h
    unfold RecordMembers.allocate at h
    split at h
    · rename_i x y rest; cases h; exact .yes (x,y) _
    · cases h
      rename_i no
      exact .no (fun x => no x.1 x.2)
  · intro h
    cases h with
    | yes => rfl
    | no absent => unfold RecordMembers.allocate; split <;> simp_all [allocation, Prod.forall]

end ViveProofs.CoreSyntax.Physical.Nominal
