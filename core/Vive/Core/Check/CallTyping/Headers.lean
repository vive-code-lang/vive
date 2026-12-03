-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Application
import Vive.Core.Check.CallBoundary

/-! A call observes the target's declared parameter types, entry and
    exit states, origins and brands. Method publication and derivation
    of structural forget evidence leave those fields intact. -/
namespace Vive.Core.Check.CallTyping
open Admission Typing

def header (q : Proc) := {callBoundary q with byteMap := none}

private def acceptsPair (g : Env) (q : Proc) (ts : List Ty) (v : Nat × Slot) :=
  Brand g.caller q (g.slot v.1) v.2 ∧ ((!v.2.live ∧ (g.ty v.1).isWindow) → g.ty v.1 = v.2.ty.subst (q.params.zip ts))

private def compatible (q : Proc) (root s : Slot) :=
  !s.ty.isByteView ∧ (s.live ∨ q.liveOnExit true s ∨ q.liveOnExit false s) → root.name ∉ s.roots

private def span (q : Proc) (w : CallWindow) :=
  Found q.args[w.position]? fun root => root.live ∧ ∀ s ∈ q.args, compatible q root s

private def allowed (g : Env) (use_ : WindowActual) :=
  (g.ty use_.slot = use_.formal ∨ (g.ty use_.slot).sharedView? = some use_.formal) ∧
    (use_.window.isSome → use_.formal.isByteView)

private theorem application (g : Env) (q : Proc) (ts : List Ty) (args : List Nat) (ws : List CallWindow) :
    Application g q ts args ws ↔
    ts.length = q.params.length ∧ args.length = q.args.length ∧
      (∀ t ∈ ts, Formed g.record g.caller.params false t) ∧ (ws.map (·.position)).Nodup ∧
      (∀ x ∈ args.zip q.args, acceptsPair g q ts x) ∧ (∀ w ∈ ws, span q w) ∧
      (∀ x ∈ actuals q ts args ws, allowed g x) ∧ (actuals q ts args ws).Pairwise (fun a b => a.compatible b) := Iff.rfl

private def mapPair (a : Nat × Slot) := (a.1,parameter a.2)

private theorem zip_params (xs : List Nat) (args : List Slot) :
    xs.zip (args.map parameter) = (xs.zip args).map mapPair := by
  induction xs generalizing args with
  | nil => simp
  | cons i xs ih => cases args <;> simp [mapPair,ih]

private theorem formals (q : Proc) : (header q).args = q.args.map parameter := rfl
private theorem types (q : Proc) : (header q).params = q.params := rfl

private theorem paired (g : Env) (q : Proc) (a : Nat × Slot) :
    acceptsPair g (header q) ts (mapPair a) ↔ acceptsPair g q ts a := Iff.rfl

private theorem protected_ (q : Proc) (a b : Slot) :
    compatible (header q) (parameter a) (parameter b) ↔ compatible q a b := Iff.rfl

private theorem window (q : Proc) (w : CallWindow) : span (header q) w ↔ span q w := by
  simp only [span,Found,formals,List.getElem?_map,List.forall_mem_map]
  cases q.args[w.position]? <;> simp [protected_,parameter,compatible,header,callBoundary,contract,Proc.liveOnExit,Slot.roots]

private theorem issued (q : Proc) : actuals (header q) ts args ws = actuals q ts args ws := by
  simp only [actuals,formals,types,zip_params,List.zipIdx_map,List.map_map,Function.comp_def,mapPair]
  rfl

theorem application_header : Application g (header f) ts args ws ↔ Application g f ts args ws := by
  simp only [application,issued,formals,types,List.length_map,zip_params,List.forall_mem_map,paired,window]

theorem transfer (same : header d = header f) (typed : Application g d ts args ws) : Application g f ts args ws :=
  application_header.mp (same ▸ application_header.mpr typed)

end Vive.Core.Check.CallTyping
