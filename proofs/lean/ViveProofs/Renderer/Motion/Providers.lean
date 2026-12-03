-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Providers
import ViveProofs.Renderer.Motion.Operands

/-! A provider's successful copy into a borrowed slot supplies
    the canonical word for its caller. The provider registry is
    an index over the actual parsed definition list. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
variable {site : Invocation} {h : Foreign.Handler} {req : Foreign.Request} {r : Foreign.Reply}

private theorem handlers (ds : List String) (sym : String) :
    (ds.filterMap Foreign.Parser.read).find? (·.name == sym) = Foreign.resolve ds sym := by
  unfold Foreign.resolve
  induction ds with
  | nil => rfl
  | cons t ds ih =>
    rw [List.findSome?_cons]
    cases read : Foreign.Parser.read t with
    | none => simp [read,ih]
    | some v => cases eq : v.name == sym <;> simp [read,eq,ih,Option.filter]

private theorem workers (ds : List String) (sym : String) :
    (ds.filterMap fun t => (Parser.parseWorker t).map (·.name)).contains sym = (Worker.resolve ds sym).isSome := by
  change _ = (Worker.resolveWith Parser.parseWorker ds sym).isSome
  induction ds with
  | nil => rfl
  | cons t ds ih =>
    rw [Worker.resolveWith_cons]
    cases read : Parser.parseWorker t with
    | none => simpa [read] using ih
    | some v =>
      by_cases eq : sym = v.name
      · simp [read,eq,Option.filter]
      · simpa [read,eq,Ne.symm eq,Option.filter,beq_eq_false_iff_ne] using ih

theorem providers_eq (ds : List String) (sym : String) :
    providers ds sym = if (Worker.resolve ds sym).isSome then none else Foreign.resolve ds sym := by
  simp only [providers,workers,←handlers]
  cases ds.filterMap Foreign.Parser.read <;> simp [unavailable]

abbrev Filled (offer : Option Foreign.Handler) (ok : Bool) (s : Store) :=
  ∀ i, supplies offer ok i → ∃ v, s i = some (cell v)

theorem delivers_word (hit : delivers offer a site (site.exit ok) key) (given : Filled (offer site.symbol) ok child) :
    Set a (site.restore a parent child) key := by
  unfold delivers at hit
  cases picked : site.referent a (a key) with
  | none => simp [picked] at hit
  | some i =>
    simp only [picked,Option.any_some,decide_eq_true_eq] at hit
    simpa only [Set,Invocation.restore,picked] using given i (hit ok rfl)

theorem supplies_worker (known : Worker.resolve ds sym = some w) : Filled (providers ds sym) ok child := by
  simp [providers_eq,known,Filled,supplies]

theorem supplies_provider (local_ : Worker.resolve ds sym = none) (read : Foreign.resolve ds sym = some h)
    (query : h.request params = some req) (done : req.release r = some out) : Filled (providers ds sym) r.ok out := by
  obtain ⟨_,_,sent⟩ := Option.bind_eq_some.mp query
  cases sent
  change h.finish params r = some out at done
  unfold Foreign.Handler.finish at done
  split at done
  · rename_i valid
    cases done
    intro i offer
    simp only [providers_eq,local_,read,Option.isSome_none,Bool.false_eq_true,↓reduceIte,supplies,Option.any_some] at offer
    obtain ⟨j,at_⟩ := Option.isSome_iff_exists.mp offer
    have bind : (i,j) ∈ h.writes r.ok := by
      obtain ⟨_,_,all,_⟩ := List.lookup_eq_some_iff.mp at_
      rw [all]; simp
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (valid _ bind).2
    exact ⟨v,by simp [Foreign.Handler.updated,at_,hv,cell]⟩
  · cases done

end ViveProofs.Renderer.Motion
