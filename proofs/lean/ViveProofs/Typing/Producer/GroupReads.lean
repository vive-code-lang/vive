-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.ParentLiveness
import ViveProofs.Typing.Producer.Scopes

/-! A constructor uses the published declaration and the attribution
    of previously issued positions in its incoming frame. An opening
    of a named parent additionally needs its descriptor to be live. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open Check.Flow.Product (composite)
open Check.Flow.AccessFacts (Guarded)

def ordinaryOpening (g : Env) : Op → Bool
  | .unpack src _ | .caseOf src _ _ false => (g.roots src).isNone
  | _ => true

theorem FormedBody.group_reads (ok : FormedBody p q plan) (made : Issued q c t) (links : Links p q c)
    (best : Vacancies.PrincipalFacts (env p q.decl plan) q.code facts) (hit : t pc = some row)
    (fetch : q.code[pc]? = some (.step op y n)) (named : ¬Unrooted q.decl) (one : composite op)
    (flat : NoPlaces (env p q.decl plan)) (plain : ordinaryOpening (env p q.decl plan) op)
    (guards : Guarded (env p q.decl plan) op) (sep : Separates (env p q.decl plan) row.live op)
    (ran : Check.transfer c.scope pc (SlotState.hasLoan row.live) row.live op = .ok out) :
    Reads (env p q.decl plan) row.live op := by
  obtain ⟨declarations,types⟩ := ok.aggregate fetch named one
  have schema := links.schema declarations
  have matched := made.aggregates (plan:=plan) ok.1.1 links.records
  have seen := ok.attributed made links best hit
  obtain ⟨_,_,legal⟩ := (ok.closed made links best).1 _ _ hit
  apply matched.reads schema links.roles (made.unplaced flat) (made.reuse legal) legal.1 one types _ guards sep ran
  unfold composite at one
  split at one
  · exact matched.pack schema types ran
  · simp [Obligations,Product,Option.isNone_iff_eq_none.mp plain]
  · exact matched.inject_of_attributed schema seen types ran
  · rename_i a tag ids borrowed
    cases borrowed <;> try trivial
    simp [Obligations,Product,Option.isNone_iff_eq_none.mp plain]
  contradiction

end ViveProofs.Typing.Producer
