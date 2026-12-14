-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel.Groups

/-! Each arm of the original lexical pair gets its own frame
    substitution. Targets and all five continuations are literal. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
open Vive.Core (Proc Line Slot)
open Vive.Frontend (parallelInputs)
open Vive.Source (statement)
open Vive.Frontend.Layouts (bindingLines)
open Schemas (Collection)
open CoreSyntax.Linked (AuthoredWorker)

def Pair.usingArgs (w : Pair) (ls rs : List String) :=
  {w with left.args := ls,right.args := rs}

structure Revised (src out : Pair) : Prop where
  shape : out = src.usingArgs out.left.args out.right.args
  left : Preserved src.left.args out.left.args
  right : Preserved src.right.args out.right.args

theorem Revised.refl (w) : Revised w w := ⟨rfl,.refl _,.refl _⟩

theorem Revised.arms (r : Revised w u) : Preserved w.left.words u.left.words ∧ Preserved w.right.words u.right.words := by
  have first := (Preserved.refl [w.left.name]).append r.left
  have second := (Preserved.refl [w.right.name]).append r.right
  rw [r.shape]
  exact ⟨first,second⟩

theorem Revised.layout (r : Revised w u) (h : Layout w.words w) : Layout u.words u := by
  obtain ⟨_,ls,rs⟩ := layout_iff.mp h
  exact layout_iff.mpr ⟨rfl,r.arms.1.excludes (fun _ t => (punctuation t).1) ls,
    r.arms.2.excludes (fun _ t => (punctuation t).2.1) rs⟩

theorem Revised.words (r : Revised w u) : Preserved w.words u.words := by
  have all := r.arms.1.append ((Preserved.refl ["|"]).append (r.arms.2.append (Preserved.refl ("->"::w.exits))))
  have same : w.exits = u.exits := (congrArg Pair.exits r.shape).symm
  unfold Pair.words; rw [←same]; exact all

theorem Revised.unchanged (r : Revised w u) (h : Unchanged fs w) : Unchanged fs u :=
  h.imp_right fun no => mt r.words.needs no

theorem Revised.input (r : Revised w u) (p : Position) :
    (p.input u).name = (p.input w).name ∧ Call.grants (p.input u).args = Call.grants (p.input w).args := by
  refine ⟨?_,?_⟩
  · rw [r.shape]; cases p <;> rfl
  · cases p <;> first | exact r.left.selectors | exact r.right.selectors

theorem Revised.given (r : Revised w u) (p : Position) (g : Given ln (p.input u)) : Given ln (p.input w) := by
  obtain ⟨x,hit,name_,grants,exit_⟩ := g
  exact ⟨x,hit,name_.trans (r.input p).1,grants.trans (r.input p).2,exit_⟩

private theorem transformed {fs : Vive.Frontend.Layouts.Scope} (c : Collection ms fs.layouts) (plain : fs.roles = []) (h : Layout w.words w)
    (ws : (statement (a : Vive.Source.Line).words).2 = "parallel" :: w.words) (ok : bindingLines fs ns a = .ok b) :
    ∃ u, (statement b.words).2 = "parallel" :: u.words ∧ Revised w u := by
  obtain ⟨t,form⟩ := textual (x:=a.content) ws
  obtain ⟨out,read,write,_⟩ := Layouts.textual form ok
  have addr : statement (Layouts.attach (statement a.words).1 out) = ((statement a.words).1,out) :=
    Layouts.attach_label (Body.statement_iff.mp rfl) (Layouts.bind_command read)
  rw [ws] at read
  obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp (Layouts.bind_command read).first
  obtain ⟨_,l,r⟩ := layout_iff.mp h
  have bar : "|" ∉ w.left.args := fun m => l (.tail _ m)
  have arrow : "->" ∉ w.right.args := fun m => r (.tail _ m)
  obtain ⟨ls,tail,left,sub,rfl⟩ := (Layouts.Cuts.parallel_iff c bar).mp read
  obtain ⟨rs,right,rfl⟩ := (Layouts.Cuts.exits arrow).mp sub
  refine ⟨w.usingArgs ls rs,?_,rfl,groups c plain left,groups c plain right⟩
  rw [write,addr]
  rfl

theorem revise {i : Nat} (h : AuthoredWorker ms v m d proc) (hit : d.body[i]? = some ln)
    (ws : (statement ln.words).2 = "parallel" :: w.words) (lay : Layout w.words w) :
    ∃ row u, h.declaration.body[i]? = some row ∧ Layouts.Authored ln row ∧
      (statement row.words).2 = "parallel" :: u.words ∧ Revised w u := by
  rcases h.mapped with identical | ⟨fs,p,q,ns,c,orig,e,each⟩
  · rw [←identical]; exact ⟨ln,w,hit,.refl _,ws,.refl _⟩
  have eq := Option.some.inj (orig.symm.trans h.opening)
  subst p
  have lanes := Layouts.Matches.array (fun _ _ h => h) each
  obtain ⟨row,pos,replace⟩ := lanes.forward (i:=i) (by simpa using hit)
  obtain ⟨u,src,rel⟩ := transformed (fs := Schemas.Groups.inHeader m fs _ ns) c rfl lay ws replace
  exact ⟨row,u,by simpa using pos,Layouts.binding replace,src,rel⟩

end ViveProofs.CoreSyntax.Ebnf.StorageCall.Parallel
