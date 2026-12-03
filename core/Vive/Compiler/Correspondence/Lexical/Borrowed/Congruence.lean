-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.EmptyViews
import Vive.Compiler.Correspondence.Lexical.Borrowed.Effects

/-! Receipt of a borrowed argument is insensitive to the base of
    an empty byte window. This holds for every finite source call
    tree, including nested stores and any task admission choices. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace Borrowed

private def install (env : Roots) (name : String) (b : Borrow) : Roots :=
  fun n => if n = name then some b else env n

private theorem extended (env : Roots.relates s t) (v : Borrow.Equivalent x y) : Roots.relates (install s n x) (install t n y) := by
  intro k d h
  by_cases e : k = n
  · simp [install,e] at h
    subst d
    exact ⟨y,by simp [install,e],v⟩
  · obtain ⟨b,h',near⟩ := env k d (by simpa [install,e] using h)
    exact ⟨b,by simpa [install,e] using h',near⟩

theorem EquivalentArgs.formals {fs : Formals} (h : EquivalentArgs xs ys) (read : fs.read xs = some (vs,env)) :
    ∃ ctx, fs.read ys = some (vs,ctx) ∧ Roots.relates env ctx := by
  induction h generalizing fs vs env with
  | nil => exact ⟨env,read,fun _ x eq => ⟨x,eq,.same⟩⟩
  | word r ih =>
    rcases fs with _|⟨_|_,fs⟩ <;> try contradiction
    obtain ⟨⟨ws,e⟩,seen,eq⟩ := Option.map_eq_some'.mp read
    cases eq
    obtain ⟨t,pos,near⟩ := ih seen
    exact ⟨t,by simp [Formals.read,pos],near⟩
  | @view x y _ _ peer _ ih =>
    rcases fs with _|⟨_|⟨n,k⟩,fs⟩ <;> try contradiction
    simp only [Formals.read] at read
    split at read <;> try contradiction
    rename_i ok
    obtain ⟨⟨ws,e⟩,seen,eq⟩ := Option.map_eq_some'.mp read
    cases eq
    obtain ⟨t,pos,near⟩ := ih seen
    refine ⟨install t n y,?_,extended near peer⟩
    rw [Formals.read,←peer.medium,if_pos ok,pos]
    rfl

theorem Formals.supply_equivalent {words : Packet} (env : Roots.relates a b) (read : supply a fs ls words = some xs) :
    ∃ ys, supply b fs ls words = some ys ∧ EquivalentArgs xs ys := by
  induction fs generalizing ls words xs with
  | nil => cases ls <;> cases words <;> cases read; exact ⟨[],rfl,.nil⟩
  | cons f fs ih =>
    cases f with
    | word =>
      cases words with
      | nil => cases ls <;> cases read
      | cons w tail =>
        obtain ⟨xs,seen,rfl⟩ := Option.map_eq_some'.mp read
        obtain ⟨ys,pos,near⟩ := ih seen
        exact ⟨.word w::ys,by simp [supply,pos],.word near⟩
    | view n k =>
      cases ls with
      | nil => cases words <;> cases read
      | cons l rest =>
        cases t : l.take a words with
        | none => simp [supply,t] at read
        | some pair =>
          obtain ⟨d,vs⟩ := pair
          obtain ⟨y,h,peer⟩ := Roots.loan env t
          simp only [supply,t,bind,Option.bind] at read
          split at read <;> try contradiction
          rename_i ok
          cases seen : supply a fs rest vs with
          | none => simp [seen] at read
          | some xs =>
            simp [seen] at read
            cases read
            obtain ⟨ys,pos,near⟩ := ih seen
            exact ⟨.view y::ys,by simp [supply,h,←peer.medium,ok,pos],.view peer near⟩

def congruent (r : Behavior ω) := ∀ {n xs ys m v s}, EquivalentArgs xs ys → r n xs m v s → r n ys m v s

theorem Program.transport {p : Program channel} (h : congruent r) (env : Roots.relates a b) :
    Region.Refines (p.reply r d a) (p.reply r d b) := by
  rintro ⟨req,ws,out⟩ m s src
  cases req with
  | launch | foreign => exact src
  | access n op =>
    obtain ⟨allow,x,seen,res⟩ := src
    obtain ⟨y,pos,e⟩ := env n x seen
    refine ⟨allow,y,pos,?_⟩
    simpa only [Channel.perform,e.access op] using res
  | procedure n ls =>
    obtain ⟨key,fn,xs,k,decl,allow,inputs,run⟩ := src
    obtain ⟨ys,pos,near⟩ := Formals.supply_equivalent env inputs
    exact ⟨key,fn,ys,k,decl,allow,pos,h near run⟩

theorem Program.activation_congr {p : Program channel} (h : congruent r) : congruent (p.activation r) := by
  rintro _ _ _ _ _ _ e ⟨d,vs,roots,log,sel,seen,body,tr⟩
  obtain ⟨ctx,pos,env⟩ := e.formals seen
  exact ⟨d,vs,ctx,log,sel,pos,body,tr.refine (transport (p := p) (r := r) h env)⟩

theorem Program.tree_congr (p : Program channel) (n : Nat) : congruent (p.tree n) := by
  induction n with
  | zero => exact fun _ x => x
  | succ n ih => exact activation_congr (p := p) (r := p.tree n) ih

theorem Program.congr (p : Program channel) : congruent p.produces := by
  rintro _ _ _ _ _ _ e ⟨n,run⟩
  exact ⟨n,tree_congr p n e run⟩

end Borrowed

end Vive.Compiler.Correspondence.Lexical
