-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Dispatch.Selection.Reader
import Vive.Core.Check.Names

/-! Locate the checked caller and all its targets in one compiled
    graph. The physical site determines the start of the route.
    Each worker's arity must match the declared transfer. -/
namespace ViveProofs.CoreSyntax.Dispatch.Selection
open Vive.Core
open Vive.Source (Dispatch)

def Workers (p : Checked) (d : Dispatch) (f : Flow) :=
  ∀ n ∈ d.targets, ∃ worker, p.findProc? n = some worker ∧ worker.decl.args.length = f.args.length

def available (p : Checked) (d : Dispatch) (f : Flow) :=
  d.targets.all fun name => (p.findProc? name).any (fun w => w.decl.args.length == f.args.length)

private theorem has (o : Option α) (b : α → Bool) : o.any b ↔ ∃ x, o = some x ∧ b x := by
  cases o <;> simp

theorem available_iff : available p d f ↔ Workers p d f := by
  simp [available,Workers,has]

def location (q : CheckedProc) (pc : Nat) := q.decl.body[pc]?.map (·.location)

structure At (p : Checked) (q : CheckedProc) (loc : String) (d : Dispatch) (f : Flow) (pc first : Nat) : Prop where
  caller : p.findProc? q.decl.name = some q
  origin : location q pc = some loc
  code : Layout q f d pc first
  workers : Workers p d f

def Site (p : Checked) (loc : String) (d : Dispatch) := ∃ q f pc start, At p q loc d f pc start

def present (p : Checked) (loc : String) (d : Dispatch) : Bool :=
  p.procs.any fun proc => (p.findProc? proc.decl.name).any fun q =>
    (List.range q.decl.body.size).any fun pc =>
      location q pc == some loc && (read q d pc).any fun r => available p d r.flow

theorem present_iff : present p loc d ↔ Site p loc d := by
  simp only [present,List.any_eq_true,has,List.mem_range,Bool.and_eq_true,beq_iff_eq,read_iff,available_iff]
  constructor
  · rintro ⟨origin,_,q,exists_,pc,_,found,r,layout,ok⟩
    have name : q.decl.name = origin.decl.name := (findDecl?_member exists_).2
    exact ⟨_,_,_,_,by simpa only [name] using exists_,found,layout,ok⟩
  · rintro ⟨q,f,pc,base,l,c,layout,workers⟩
    obtain ⟨_,site,_⟩ := Option.map_eq_some'.mp c
    exact ⟨q,(findDecl?_member l).1,q,l,pc,(Array.getElem?_eq_some_iff.mp site).1,c,⟨f,base⟩,layout,workers⟩

end ViveProofs.CoreSyntax.Dispatch.Selection
