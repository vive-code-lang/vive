-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Words
import ViveProofs.Renderer.Hosted.Contract
import Vive.Compiler.Correspondence.Lexical.Hosted.Occupancy

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Core.Native.ScalarC.Hosted (Catalog Covers Ports)
open Vive.C.Scalar.Foreign (Reply Words Host)
open Interleaving
open ViveProofs.Renderer.Hosted (produced written sees)
open Vive.Compiler.Correspondence.Lexical (HostFrame)

namespace WordService
variable {frames : Catalog} {p : Checked} {send : Service σ}

def Stages (frames : Catalog) (send : Service σ) := Native.ScalarC.Hosted.Supplies frames (delivered send)

theorem contract {kind : NativeLeaf} (h : Covers frames p) (full : Stages frames send) (found : Machine.findProc p key = .ok q)
    (leaf : q.decl.nativeLeaf = some kind) (ran : immediate (poll frames send) kind args m s out t) :
    Provider.Contract (Provider.stored p.records) q.decl args m out := by
  rw [issued] at ran
  cases kind <;> try contradiction
  case external name =>
    obtain ⟨ps,r,sel,go,rfl⟩ := ran
    obtain ⟨rfl,typ⟩ := sees h found leaf sel
    exact ⟨⟨_,written typ (full _ _ _ _ _ _ sel go),produced ..⟩,.empty⟩

/-- All scheduler and lexical supplier contracts follow from
    symbol compatibility and initialization of published words. -/
theorem supplies (h : Covers frames p) (full : Stages frames send) :
    Supplies p names (driver (poll frames send)) (poll frames send) where
  linked := driver.linked _
  replies := by
    intro n _ q found local_ args m x out y run _
    obtain ⟨_,leaf⟩ := Option.isSome_iff_exists.mp local_
    have sel : Machine.findProc p n = .ok q := by rw [Machine.findProc,found]
    rw [driver.linked _ sel leaf] at run
    exact contract h full sel leaf run
  words := by
    rw [issued]
    exact HostFrame.conforms_of_supplies (ViveProofs.Renderer.Hosted.supplies h full)

abbrev Generator (σ : Type) := String → Words → σ → Option (Bool × (Nat → UInt64)) × σ

def answer (ps : Ports) (data : Bool × (Nat → UInt64)) : Reply :=
  ⟨data.1,Array.ofFn (fun i : Fin ps.length => some (data.2 i.val))⟩

def fill (frames : Catalog) (g : Generator σ) : Service σ := fun n args st =>
  let r := g n args st
  (r.1.map (answer ((frames n).getD [])),r.2)

theorem stages (frames : Catalog) (g : Generator σ) : Stages frames (fill frames g) := by
  intro n args st reply z ps found go i mode loc _
  have b := (List.getElem?_eq_some_iff.mp loc).1
  have eq := (Prod.mk.inj go).1
  rw [found] at eq
  cases hit : (g n args st).1 <;> simp [hit] at eq
  cases eq
  simp [Reply.get,answer,b]

def build (frames : Catalog) (g : Generator σ) := poll frames (fill frames g)

theorem realizes (h : covers frames p) (g : Generator σ) :
    Supplies p names (driver (build frames g)) (build frames g) :=
  supplies (covered h) (stages frames g)

end WordService

end ViveProofs.Scheduling.Admission.Dynamic.External
