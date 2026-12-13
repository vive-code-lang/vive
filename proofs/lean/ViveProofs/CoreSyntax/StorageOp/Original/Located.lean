-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Original.Scan
import ViveProofs.CoreSyntax.StorageOp.Original.Substitution
import ViveProofs.CoreSyntax.StorageOp.Original.Worker

/-! The source interval supplies the actual text of a typed
    statement. The declaration, worker and compiler stages all
    refer to the command after removal of its optional label. -/
namespace ViveProofs.CoreSyntax.StorageOp.Original
open Vive.Source (statement)
open Ebnf (Accepts)
open Grammar (Rules)

theorem present (w : Linked.AuthoredWorker ms v m d p) (mem : row ∈ d.body)
    (text : row.content = .text row.words) (src : Plain (statement row.words).2) :
    ∃ i, w.declaration.body[i]? = some row ∧
      Body.command (Linked.locatedRow w.input.path w.declaration i row) ∈ p.body := by
  obtain ⟨i,kept⟩ := Array.mem_iff_getElem?.mp (retained w.mapped mem text src.1)
  obtain ⟨_,_,_,read⟩ := w.typed
  refine ⟨i,kept,emitted (ln := Linked.locatedRow w.input.path w.declaration i row) text src ?_ read⟩
  exact Array.mem_iff_getElem?.mpr ⟨i,by simp [kept]⟩

theorem statement_ (w : Linked.AuthoredWorker ms v m d p) (ok : Statements g p.body)
    (mem : row ∈ d.body) (text : row.content = .text row.words)
    (raw : Plain (statement row.words).2) (body : Authored.Words row.words) :
    Accepts g Ebnf.StorageProc.op (statement row.words).2 := by
  obtain ⟨_,_,hit⟩ := present w mem text raw
  exact ok _ hit rfl (words body) rfl

def Commands (g : Rules) (rows : List Vive.Source.Rows.Row) :=
  ∀ r ∈ rows, Plain (statement (File.written r)).2 → Accepts g Ebnf.StorageProc.op (statement (File.written r)).2

theorem included (site : File.Interval file hd rows d) (mem : row ∈ rows) (nonempty : File.written row ≠ []) :
    File.lineAt file row ∈ d.body := by
  apply Array.mem_toList.mp
  rw [site.instructions,File.retained,List.mem_filterMap]
  exact ⟨row,mem,if_neg nonempty⟩

theorem interval (site : File.Interval file hd rows d) (w : Linked.AuthoredWorker ms v m d p)
    (ok : Statements g p.body) : Commands g rows := by
  intro row mem raw
  have nonempty : File.written row ≠ [] := by
    intro eq
    have bad := raw.1.1
    simp [eq,statement] at bad
  have inside := included site mem nonempty
  exact statement_ w ok inside rfl raw (Authored.tokens row.slice.toString)

theorem admitted (proof : Bound.Observed g o p) (w : Linked.AuthoredWorker ms v m d p)
    (site : File.Interval file hd rows d) (profile : Profile p)
    (flat : Vive.Core.ExclusiveSlices.NoChildren p) (scalar : p.floatFamily = false) : Commands g rows :=
  interval site w (observed proof profile (Bound.ordinary w.toWorker).2 flat scalar)

end ViveProofs.CoreSyntax.StorageOp.Original
