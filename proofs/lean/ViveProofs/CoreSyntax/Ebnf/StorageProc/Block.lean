-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageProc.Lead
import ViveProofs.CoreSyntax.Ebnf.StorageProc.Body

/-! A complete typed block derives from one lexical signature,
    the ordered body, and the physical closing marker. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageProc
open Grammar (Rules)

def words (hd : List String) (rows : List (List String)) := printed hd ++ rows.flatMap printed ++ ["end","\n"]

def Form (g : Rules) (hd : List String) (rows : List (List String)) := Head hd ∧ Contents g rows

instance : Decidable (Form g hd rows) := by unfold Form; infer_instance

theorem Link.written (s : Link g) (h : Form g hd rows) : Represented g (.ref "storage-proc") (words hd rows) := by
  obtain ⟨⟨p,n,head⟩,next⟩ := h
  have begin_ := s.head head
  have finish : Represented g close ["end","\n"] := Represented.ofWords ((Written.lit "end").seq Written.nl)
  refine Represented.ref (s.forms "storage-proc" block (by simp [shapes])) ?_
  rw [words,List.append_assoc]
  exact begin_.seq ((s.body next).seq finish)

def Block (g : Rules) (hd : List String) (rows : List (List String)) :=
  Form g hd rows ∧ Represented g (.ref "storage-proc") (words hd rows)

theorem Link.block_iff (s : Link g) : Form g hd rows ↔ Block g hd rows :=
  ⟨fun h => ⟨h,s.written h⟩,And.left⟩

theorem Link.procedure_iff (s : Link g) (d : Vive.Source.Declaration) (authored : d.header.words = Vive.Source.visibleHeader ws) :
    (d.words.head? = some "proc" ∧ (d.parseProcedure >>= fun p => Vive.Core.declaredProc p.name).isOk) ∧
      Contents g (d.body.toList.map Vive.Source.Line.words) ↔ Block g ws (d.body.toList.map Vive.Source.Line.words) := by
  rw [head_iff d authored]; exact s.block_iff

end ViveProofs.CoreSyntax.Ebnf.StorageProc
