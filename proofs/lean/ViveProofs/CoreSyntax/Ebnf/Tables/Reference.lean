-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Reference
import ViveProofs.CoreSyntax.Ebnf.Tables.Block

/-! Certify the original table header and every nontrivial row.
    The resulting block derives the entire storage production. -/
namespace ViveProofs.CoreSyntax.Ebnf.Reference
open Vive.Source (Declaration)
open Vive.Core (Result)

def tableRules (r : Reference md) : Tables.Rules r.rules := ⟨r.tables,r.storage⟩

def readTable (r : Reference md) (d : Declaration) : Result (PLift (Tables.Block r.rules d.header.words (Tables.present d))) :=
  if valid : Tables.Block r.rules d.header.words (Tables.present d) then .ok ⟨valid⟩
  else .error s!"{d.header.location}: expected a literal table header and rows"

theorem table_iff (r : Reference md) :
    (r.readTable d).isOk ↔ Tables.Block r.rules d.header.words (Tables.present d) := by
  unfold readTable
  split <;> simp_all [Except.isOk,Except.toBool]

end ViveProofs.CoreSyntax.Ebnf.Reference
