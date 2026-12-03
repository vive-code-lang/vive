-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Peeling.Unit
import Vive.C.Scalar.Header.SignedShift
import ViveProofs.Renderer.Peeling.Required
import ViveProofs.Renderer.Control.Program

/-! Corresponding worker stores are identical. The ordinary program
    carries the original label at each active and suspended frame.
    A suspension records the validity of either continuation after
    restoring the result cells. -/
namespace ViveProofs.Renderer.Peeling
open Vive.C.Scalar Vive.C.Scalar.Peeling
variable {h c : Worker}

theorem address (p : Pair h c) : c.address = h.address := by
  unfold Worker.address Worker.vars
  rw [p.params,p.locals]

theorem cells (p : Pair h c) : c.storage xs = h.storage xs := by
  unfold Worker.storage Worker.vars
  rw [p.params,p.locals]

theorem helpers (p : Pair h c) (linked : SignedShift.Linked defs c.shifts) : SignedShift.Linked defs h.shifts :=
  List.all_eq_true.mpr fun _ hit => List.all_eq_true.mp linked _ (p.shifts hit)

theorem resolver (link : Units hs cs) (sym : String) :
    Workers (Worker.resolve hs sym) (Worker.resolve cs sym) := by
  change Workers (Worker.resolveWith Parser.parseWorker hs sym) (Worker.resolveWith Parser.parseWorker cs sym)
  induction link with
  | empty => exact .absent
  | @more hot cold _ _ pair _ _ ih =>
    rw [Worker.resolveWith_cons,Worker.resolveWith_cons]
    generalize Parser.parseWorker hot = a at *
    generalize Parser.parseWorker cold = b at *
    cases pair with
    | absent => exact ih
    | @present h c p =>
      by_cases named : c.name = sym
      · simpa [Option.filter,p.named,named] using Workers.present p
      · simpa [Option.filter,p.named,named,beq_eq_false_iff_ne] using ih

theorem foreign (link : Units hs cs) (sym : String) :
    Foreign.resolve hs sym = Foreign.resolve cs sym := by
  unfold Foreign.resolve
  induction link with
  | empty => rfl
  | more _ eq _ ih => simp only [List.findSome?_cons,eq,ih]

inductive Parents : List Program.Saved → List Program.Saved → Prop where
  | empty : Parents [] []
  | waiting (pair : Pair hot cold) (ready : Receipt pair.plan site hot.address s) (rest : Parents hs cs) :
      Parents (⟨hot,s,site⟩::hs) (⟨cold,s,(coord pair.plan).call site⟩::cs)

inductive Related : Program.State → Program.State → Prop where
  | undefined : Related .undefined .undefined
  | done : Related (.returned ok s) (.returned ok s)
  | active (pair : Pair hot cold) (held : Required pair.plan hot.address cur.label cur.store) (stack : Parents hs cs) :
      Related (.running hot cur hs) (.running cold ((coord pair.plan).exit cur) cs)

theorem frames (p : Pair h c) (pair : Parents hs cs) (s : Store) :
    Related (.running h ⟨h.entry,s⟩ hs) (.running c ⟨c.entry,s⟩ cs) := by
  rw [←p.entry]
  exact .active p (unrestricted p.fresh) pair

theorem initial (u : Units hs cs) (sym : String) (s : Store) :
    Related (Program.start hs sym s) (Program.start cs sym s) := by
  have link := resolver u sym
  unfold Program.start
  generalize Worker.resolve hs sym = a at *
  generalize Worker.resolve cs sym = b at *
  cases link with
  | absent => exact .undefined
  | present p => exact frames p .empty _

theorem resumed (pair : Pair h c) (ready : Receipt pair.plan site h.address s) (rest : Parents hs cs) :
    let r := (coord pair.plan).call site
    Related (.running h ⟨site.exit ok,site.restore h.address s child⟩ hs)
      (.running c ⟨r.exit ok,r.restore c.address s child⟩ cs) := by
  dsimp only
  rw [address pair,Control.restore,Control.continuation]
  exact .active pair (ready _ _) rest

theorem returns (p : Parents hs cs) (ok : Bool) (s : Store) :
    Related (Program.finish ok s hs) (Program.finish ok s cs) := by
  cases p with
  | empty => exact .done
  | waiting pair ready rest => exact resumed pair ready rest

end ViveProofs.Renderer.Peeling
