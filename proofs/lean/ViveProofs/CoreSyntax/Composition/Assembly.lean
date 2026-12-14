-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Decision
import ViveProofs.CoreSyntax.Ebnf.Assembly.Reference
import ViveProofs.CoreSyntax.Composition.Rows

/-! With calls admitted, a block has the original header and ordered
    target/member rows. After expansion, each member comes directly
    from the physical grammar. -/
namespace ViveProofs.CoreSyntax.Composition
open Ebnf (Reference Segments Grouped Accepts)
open Grammar.Rule (ref)
open Vive.Source (Signature)
open Grammar (Closed Sentence Rules)

def SignatureForm (cg : Grammar.Rules) (args : List String) :=
  ∃ s : Segments, s.words = args ∧ s.canonical ∧ Grouped cg (ref "storage-signature") s.groups

def signatureForm (r : Reference md) (ws) : Decidable (SignatureForm r.rules ws) :=
  letI := existsOk (Signature.parse ws)
  decidable_of_iff _ r.methods.signature_iff

def AssemblyHead (cg : Grammar.Rules) : List String → Prop
  | "asm"::"proc"::n::args => Header.Name n ∧ SignatureForm cg args
  | _ => False

def assemblyHead (r : Reference md) (ws) : Decidable (AssemblyHead r.rules ws) := by
  unfold AssemblyHead
  split
  · rename_i n args
    letI := signatureForm r args
    letI : Decidable (Header.Name n) := decidable_of_iff (Vive.Identifier.valid n true) (Grammar.Lexical.name_iff n true)
    infer_instance
  · infer_instance

theorem assembly_pieces (head : AssemblyHead cg ws) :
    ∃ n, ∃ s : Segments, ws = ["asm","proc",n] ++ s.words ∧ Header.Name n ∧ s.canonical ∧
      Grouped cg (ref "storage-signature") s.groups := by
  unfold AssemblyHead at head
  split at head
  · obtain ⟨n,s,e,ok,d⟩ := head
    exact ⟨_,s,by rw [e]; rfl,n,ok,d⟩
  · contradiction

def Target (cg : Grammar.Rules) (s : String) :=
  match words true s with
  | "target"::ws => Accepts cg (.ref "assembly-target") ws
  | _ => False

instance : Decidable (Target cg s) := by unfold Target; split <;> infer_instance

def Member (cg : Grammar.Rules) (s : String) := Accepts cg (.ref "assembly-member") (words true s)

instance : Decidable (Member cg s) := inferInstanceAs (Decidable (Accepts _ _ _))

def Start (sg cg : Rules) (path s : String) :=
  Target cg s ∨ Sentence sg "fragment-call" path s .mixed

def start (c : Closed sg) (cg : Rules) (path s : String) : Decidable (Start sg cg path s) :=
  letI := sentence c "fragment-call" path s .mixed
  inferInstanceAs (Decidable (_ ∨ _))

def Item (sg cg : Rules) (path s : String) := Member cg s ∨ Start sg cg path s

def item (c : Closed sg) (cg : Rules) (path s : String) : Decidable (Item sg cg path s) :=
  letI := start c cg path s
  inferInstanceAs (Decidable (_ ∨ _))

def SectionRows (first more : String → Prop) : List String → Prop
  | x::xs => first x ∧ ∀ v ∈ xs, more v
  | [] => False

instance [DecidablePred p] [DecidablePred q] : Decidable (SectionRows p q xs) :=
  match xs with
  | [] => .isFalse id
  | _::_ => inferInstanceAs (Decidable (_ ∧ ∀ v ∈ _, q v))

abbrev Sections (cg : Rules) (member : String → Prop) := SectionRows (Target cg) (fun v => Target cg v ∨ member v)

abbrev CoreSections (cg : Rules) := Sections cg (Member cg)

def AssemblyBlock (cg : Rules) (parts : List String → Prop) (hd : String) (xs : List String) :=
  AssemblyHead cg (words false hd) ∧ Ended true xs parts

abbrev Assembly (cg : Rules) (member : String → Prop) := AssemblyBlock cg (Sections cg member)

abbrev SourceSections (sg cg : Rules) (path : String) := SectionRows (Start sg cg path) (Item sg cg path)

abbrev SourceAssembly (sg cg : Rules) (path : String) := AssemblyBlock cg (SourceSections sg cg path)

def TypedAssembly (sg : Rules) (path : String) (parts : List String → Prop) (hd : String) (xs : List String) :=
  Sentence sg "assembly-header" path hd .mixed ∧ Ended true xs parts

def InstructionBlock (sg cg : Rules) (path : String) (parts : List String → Prop) (hd : String) (xs : List String) :=
  AssemblyBlock cg parts hd xs ∨ TypedAssembly sg path parts hd xs

abbrev MixedAssembly (sg cg : Rules) (path : String) := InstructionBlock sg cg path (SourceSections sg cg path)

def InstructionHeader (sg cg : Rules) (path hd : String) :=
  AssemblyHead cg (words false hd) ∨ Sentence sg "assembly-header" path hd .mixed

def instructionHeader (s : Closed sg) (r : Reference md) (path hd : String) :
    Decidable (InstructionHeader sg r.rules path hd) :=
  letI := assemblyHead r (words false hd)
  letI := sentence s "assembly-header" path hd .mixed
  inferInstanceAs (Decidable (_ ∨ _))

def instructionBlock (s : Closed sg) (r : Reference md) (path : String) (parts : List String → Prop)
    [DecidablePred parts] (hd xs) : Decidable (InstructionBlock sg r.rules path parts hd xs) :=
  letI := instructionHeader s r path hd
  letI := ended true xs parts (fun _ => inferInstance)
  decidable_of_iff (InstructionHeader sg r.rules path hd ∧ Ended true xs parts) or_and_right

def mixedAssembly (s : Closed sg) (r : Reference md) (path hd : String) (xs : List String) :
    Decidable (MixedAssembly sg r.rules path hd xs) :=
  letI : DecidablePred (Start sg r.rules path) := start s r.rules path
  letI : DecidablePred (Item sg r.rules path) := item s r.rules path
  instructionBlock s r path _ hd xs

end ViveProofs.CoreSyntax.Composition
