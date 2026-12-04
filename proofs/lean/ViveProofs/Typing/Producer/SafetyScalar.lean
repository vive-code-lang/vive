-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.SafetyAgreement
import ViveProofs.Typing.Producer.SharedProjection

/-! Read-only forwarding plans are computed over the safety graph. A
    selected worker can use the portion of a plan naming other selected
    workers. Read allocation preserves formal positions at every call
    and all operations that could change a shared scalar. -/
namespace ViveProofs.Typing.Producer.SafetyAgreement
open Vive.Core Vive.Core.Typing
open ScalarInputs SharedProjection
open Vive.Core.Typing.Allocation (keeps_iff forwards_eq)

private def stored : Instr → Option Nat
  | .step (.byteStore j ..) .. => some j
  | _ => none

private theorem stored_eq (m : ReadMap) (ins : Instr) : stored (m.instruction ins) = stored ins := by
  cases ins <;> try rfl
  rename_i op y z
  cases op <;> try rfl
  case destination a | object a | host a | protocol a | bank a => cases a <;> rfl

theorem scalar {n : Notes} (map_ : Matches g s) (targets : Packages.Preparation.Targets g)
    (scope_ : ScalarScope g) (shapes : ∀ q ∈ g.procs, CodeShape q) (vis : Requirements.Visits g n)
    (read : ReadPlan s key) (hit : (g.findProc? key.1).isSome) :
    ∃ held, key ∈ held ∧ Retains g n.active held := by
  obtain ⟨xs,seed,each⟩ := read
  refine ⟨retain g (.ofList xs),kept.mpr ⟨(inSet ..).mpr seed,hit⟩,?_⟩
  intro k used
  obtain ⟨prior,present⟩ := kept.mp (Std.HashSet.mem_toList.mp used)
  obtain ⟨q,found⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨mem,name⟩ := findDecl?_member found
  obtain ⟨r,other,align⟩ := map_ q mem
  obtain ⟨worker,selected,ready⟩ := each k ((inSet ..).mp prior)
  rw [name] at other
  cases Option.some.inj (other.symm.trans selected)
  obtain ⟨slot,arg,ty,provider,rows⟩ := ready.input (scope_.worker mem) align.decl
  refine ⟨q,found,slot,arg,provider,?_⟩
  rintro ⟨ins,pc⟩ loc active
  have fetch : q.code[pc]? = some ins := by simpa using List.mem_zipIdx_iff_getElem?.mp loc
  have body := local_ (shapes q mem) fetch
  have visit := vis q mem pc body (name.symm ▸ active) (Array.getElem?_eq_some_iff.mp fetch).1
  obtain ⟨m,_,at_⟩ := align.scan pc ins visit fetch
  have permitted := rows body.1 _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? at_))
  have separate : ∀ j x v size y z, m.instruction ins = .step (.byteStore j x v size) y z → k.2 ≠ j := by
    rintro j x v size y z site rfl
    have same : stored ins = some k.2 := by rw [←stored_eq m,site]; rfl
    unfold stored at same
    split at same <;> try contradiction
    cases Option.some.inj same
    have stored := scope_.stores _ mem _ _ _ _ _ _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? fetch)) slot arg
    simp [ty] at stored
  obtain ⟨safe,children⟩ := permits_keeps (d := q.decl) ty separate permitted
  rw [forwards_eq] at children
  refine ⟨(keeps_iff ..).mp safe,fun child forwarded => kept.mpr ⟨(inSet ..).mpr (children forwarded),?_⟩⟩
  exact target targets mem body visit fetch (.inr ⟨_,forwarded⟩)

end ViveProofs.Typing.Producer.SafetyAgreement
