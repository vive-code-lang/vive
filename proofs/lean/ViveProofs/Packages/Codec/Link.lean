-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Catalog
import ViveProofs.Packages.Declarations.Layers
import ViveProofs.Packages.Resolution.Trace

/-! Typed records, selection tables and resident edits survive
    structured archive transport and the subsequent package link. -/
namespace ViveProofs.Packages.Codec
open Vive.Core Vive.Compiler.Package
open Lean (fromJson? toJson)
variable {us vs : List Image}

def recover (u : Image) : Result Image := fromJson? (toJson u)
def reopen (units : List Image) := units.mapM recover

private theorem inputs {f : Image → α} (copy : ∀ u v, Claims u v → f v = f u) (ok : reopen us = .ok vs) :
    vs.map f = us.map f := by
  unfold reopen at ok
  induction us generalizing vs with
  | nil => cases ok; rfl
  | cons u us ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨v,first,more⟩ := Result.bind_ok ok
    obtain ⟨_,next,rest⟩ := Result.bind_ok more
    cases rest
    simp only [List.map_cons,copy _ _ (recovered u first),ih next]

private theorem records (ok : reopen us = .ok vs) : vs.map (·.records) = us.map (·.records) :=
  inputs (fun _ _ h => h.records) ok

theorem grounding (orig : Resolution.Grounded sources us) (ok : reopen us = .ok vs) : Resolution.Grounded sources vs := by
  intro v used name slot pub
  obtain ⟨u,m,read⟩ := (mapM_iff ok).mp used
  have same := (recovered u read).methods
  rw [same] at pub
  exact .transfer (orig u m _ _ pub) same

theorem owners (base : Declarations.Owned us) (ok : reopen us = .ok vs) : Declarations.Owned vs := by
  intro v used
  obtain ⟨u,m,read⟩ := (mapM_iff ok).mp used
  rw [(recovered u read).records]
  exact base u m

private theorem supplied (ok : reopen us = .ok vs) : Declarations.supplied vs = Declarations.supplied us := by
  unfold Declarations.supplied List.flatMap
  rw [records ok]

private theorem index (ok : reopen us = .ok vs) : Declarations.owner vs = Declarations.owner us := by
  funext n
  let pick := fun (rs : List Record) => (Declarations.find Record.name rs n).isSome
  have at_ (xs : List Image) : Declarations.owner xs n = (xs.map (·.records)).findIdx pick := by
    induction xs with
    | nil => rfl
    | cons u xs ih =>
      unfold Declarations.owner at *
      simp [List.findIdx_cons,pick,ih]
  rw [at_,at_,records ok]

theorem layers (ok : reopen us = .ok vs) : Declarations.Layered vs ↔ Declarations.Layered us := by
  simp only [Declarations.Layered,Declarations.OrderedBy,index ok,supplied ok]

private def table (methods : MethodTable) : Image := ⟨[],[],[],methods,[],[],none,none⟩

private theorem methods (same : vs.map (·.methods) = us.map (·.methods)) : mergeMethods vs = mergeMethods us := by
  have strip (xs : List Image) : mergeMethods xs = mergeMethods ((xs.map (·.methods)).map table) := by
    unfold mergeMethods
    simp only [List.forIn_map]
    rfl
  rw [strip vs,strip us,same]

private theorem shared (ok : reopen us = .ok vs) (left : coalesce us = .ok u) (right : coalesce vs = .ok v) :
    Claims u v := by
  have a := Declarations.coalesced left
  have b := Declarations.coalesced right
  have mt : vs.map (·.methods) = us.map (·.methods) := inputs (fun _ _ h => h.methods) ok
  have edits : vs.map (·.residents) = us.map (·.residents) := inputs (fun _ _ h => h.residents) ok
  constructor
  · rw [a.records.order,b.records.order]
    exact supplied ok
  · exact Except.ok.inj (b.methods.symm.trans ((methods mt).trans a.methods))
  · rw [a.residents.order,b.residents.order]
    unfold List.flatMap
    rw [edits]

private theorem local_ (ran : link us = .ok g) :
    ∃ u, coalesce us = .ok u ∧ g.records = u.records ∧ mergeMethods [u] = .ok g.methods ∧ g.residentEdits = u.residents := by
  obtain ⟨u,snap,more⟩ := Result.bind_ok ran
  obtain ⟨_,parse,rest⟩ := Result.bind_ok more
  obtain ⟨_,table,finish⟩ := Result.bind_ok (Vive.Compiler.Package.linkedImports_ok parse)
  cases finish; cases rest
  rw [Compiler.ByteLiterals.intern_eq]
  exact ⟨u,snap,by simp,table,by simp⟩

theorem linked (ok : reopen us = .ok vs) (orig : link us = .ok a) (copy : link vs = .ok b) :
    b.records = a.records ∧ b.methods = a.methods ∧ b.residentEdits = a.residentEdits := by
  obtain ⟨u,h,rs,mt,ed⟩ := local_ orig
  obtain ⟨v,k,rs',mt',ed'⟩ := local_ copy
  obtain ⟨r,m,e⟩ := shared ok h k
  have matched := methods (vs := [v]) (us := [u]) (by simp [m])
  exact ⟨rs'.trans (r.trans rs.symm),Except.ok.inj (mt'.symm.trans (matched.trans mt)),ed'.trans (e.trans ed.symm)⟩

theorem qualified (owned : Declarations.Owned us) (order : Declarations.Layered us)
    (ok : reopen us = .ok vs) (link_ : link vs = .ok g) :
    g.records = Declarations.supplied us ∧ Records.Valid g.records :=
  ⟨(Declarations.linked link_).order.trans (supplied ok),Declarations.typed link_ (owners owned ok) ((layers ok).mpr order)⟩

end ViveProofs.Packages.Codec
