-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Transport.Route
import ViveProofs.CoreSyntax.Policy.Admission

/-! Closed admission of a program gives a published worker for
    every ordinary named body. Every direct invocation in that
    input has a corresponding call in the allocated worker. The
    requirement solver reviews the policy on that invocation. -/
namespace ViveProofs.CoreSyntax.Policy.Transport
open Vive.Core

def Ordinary (d : Proc) := (d.nativeLeaf.isSome || d.isMethod) = false

structure Published (o : Admission.Origin) (g : Checked) (d : Proc) where
  path : Diagnostics.Sites.Path o
  source : path.input = d
  proc : CheckedProc
  lookup : g.findProc? d.name = some proc
  frame : o.Frame proc path.candidate
  reviewed : ReviewedProgram g

variable {o : Admission.Origin}

theorem Published.identity (p : Published o g d) :
    (p.proc.decl.name,p.proc.decl.origin,p.proc.decl.params) = (d.name,d.origin,d.params) := by
  have eq := Transport.identity p.path p.frame
  rwa [p.source] at eq

theorem Published.route {pc : Nat} (p : Published o g d) (site : d.body[pc]? = some ln) (call_ : Direct ln) :
    Nonempty (Route p.path p.proc pc ln) :=
  Transport.route p.path p.frame (by rw [p.source]; exact site) call_

def Route.app {s : Diagnostics.Sites.Path o} (r : Route s q i ln) : Requirements.Application := ⟨r.choice.target.name,r.choice.types⟩

theorem Route.location {s : Diagnostics.Sites.Path o} (r : Route s q i ln) : r.row.location = ln.location := by
  have eq := congrArg Line.location r.same
  exact eq

theorem Route.limited {s : Diagnostics.Sites.Path o} (r : Route s q i ln) (limit : ln.effectLimit = some ps) :
    Inventory.Limited q r.pc r.row r.app ps := by
  have eq := congrArg Line.effectLimit r.same
  exact ⟨r.output.1,eq.trans limit,_,r.windows,r.output.2⟩

structure Restriction (p : Published o g d) (pc : Nat) (ln : Line) (ps : List Effects.Permit) where
  route : Route p.path p.proc pc ln
  review : Review g p.proc route.pc route.row route.app ps

theorem Published.restriction {pc : Nat} (p : Published o g d) (site : d.body[pc]? = some ln) (call_ : Direct ln)
    (limit : ln.effectLimit = some ps) : Nonempty (Restriction p pc ln ps) := by
  obtain ⟨r⟩ := p.route site call_
  obtain ⟨review⟩ := p.reviewed _ (findDecl?_member p.lookup).1 _ _ _ _ (r.limited limit)
  exact ⟨⟨r,review⟩⟩

theorem Restriction.resources {p : Published o g d} (r : Restriction p pc ln ps) (mono : d.params = []) :
    Resources r.review.trace.ctx r.review.app ps :=
  (r.review.concrete ((Prod.mk.inj (Prod.mk.inj p.identity).2).2.trans mono)).resources

theorem publish (h : o.Produces src mode ex g) (member : d ∈ o.source.procs) (body : Ordinary d)
    (names : (g.procs.map (·.decl.name)).Nodup) (reviewed : ReviewedProgram g) : Nonempty (Published o g d) := by
  obtain ⟨s,rfl,q,mem,frame⟩ := worker h member body
  have found := findDecl?_named names mem
  have name := (Prod.mk.inj (identity s frame)).1
  rw [name] at found
  exact ⟨⟨s,rfl,q,found,frame,reviewed⟩⟩

def Publication (p : Program) (g : Checked) := ∃ o : Admission.Origin, o.Produces p false {} g ∧
  ∀ d ∈ o.source.procs, Ordinary d → Nonempty (Published o g d)

theorem checked (ok : Vive.Core.check src = .ok g) : Publication src g := by
  obtain ⟨o,ok_⟩ := check_bodies ok
  exact ⟨o,ok_,fun _ mem direct => publish ok_ mem direct (check_unique ok) (fun _ m _ _ _ _ => admit ok m)⟩

end ViveProofs.CoreSyntax.Policy.Transport
