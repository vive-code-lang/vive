-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Cross
import ViveProofs.CoreSyntax.Logical.Dispatch

/-! An indented body resumes at its indexed physical row or the final cursor. -/
namespace ViveProofs.CoreSyntax
open File (CursorAt)

theorem Logical.Capture.resume (found : Logical.Capture text r code stop) (auth : File.Authored text r)
    (cur : CursorAt text r.after) : CursorAt text stop := by
  have source := congrArg Prod.snd ((Logical.indented_iff auth).mpr found)
  simp only [Vive.Source.Rows.indented,auth.source] at source
  rw [←source]
  exact cur.seekBy _ _

end ViveProofs.CoreSyntax
