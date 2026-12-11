-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Windows.Parent
import ViveProofs.Effects.Generation.Statements

namespace ViveProofs.Scheduling.Scope.Windows
open Vive.Surface Vive.Surface.Concurrency

open Effects.Generation (subblocks)

/-- Lexical descendants include every possible arm, the body of
    each repeating loop and the bodies of nested task scopes. -/
def regions : Stmt → Array (Array Stmt)
  | .taskScope _ body => #[body]
  | st => subblocks st

inductive Occurs (target : Stmt) : Array Stmt → Prop where
  | here (hit : target ∈ body) : Occurs target body
  | under (hit : st ∈ body) (sub : xs ∈ regions st) (next : Occurs target xs) : Occurs target body

def Distinct (w binding : Token) := binding.text = w.text → binding.toSite.key = w.toSite.key

/-- A statement preserves the address used for the extent. Writes
    resolve to other declarations. New bindings at the same spelling
    identify the original declaration. -/
def Untouched (fn : CheckedFunction) (w : Token) : Stmt → Prop
  | .assign t _ | .assignField t .. | .store t .. => origin fn t ≠ some w.toSite.key
  | .bind t .. | .capture t _ | .usingOwner _ t _ | .count t .. => Distinct w t
  | .unpack _ names _ | .patternBind _ names .. => ∀ n ∈ names, Distinct w n
  | .matchValue _ _ arms => ∀ a ∈ arms, ∀ n ∈ a.2.1, Distinct w n
  | _ => True

def Fixed (fn : CheckedFunction) (token : Token) (body : Array Stmt) := ∀ s, Occurs s body → Untouched fn token s

private theorem names {ts : Array Token} (clear : ∀ i (h : i < ts.size), Distinct w ts[i]) :
    ∀ n ∈ ts, Distinct w n := by
  intro n hit
  obtain ⟨i,h,rfl⟩ := Array.mem_iff_getElem.mp hit
  exact clear i h

private theorem descend (clear : changesExtent fn w body = false) (hit : st ∈ body) :
    Untouched fn w st ∧ ∀ xs ∈ regions st, changesExtent fn w xs = false := by
  rw [changesExtent.eq_def] at clear
  have one := Array.any_eq_false'.mp clear ⟨st,hit⟩ (by simp)
  cases st <;> simp [-Array.any_eq_false,Array.any_eq_false',Untouched,Distinct,regions,subblocks] at one ⊢ <;> try assumption
  case unpack => exact names one
  case patternBind => exact ⟨names one.1,one.2⟩
  case matchValue _ _ arms =>
    rw [← Array.size_attach (xs := arms),Array.any_eq_false'] at one
    simp at one
    exact ⟨fun a b c h => names (one a b c h).1,fun c a b h => (one a b c h).2⟩

theorem unchanged (clear : changesExtent fn w body = false) : Fixed fn w body := by
  intro st at_
  induction at_ with
  | here hit => exact (descend clear hit).1
  | under hit sub _ ih => exact ih ((descend clear hit).2 _ sub)

/-- The last bound still names the binding that converted the
    original mutable root’s length to a declared numeric domain. -/
def Sized (types : TypeEnv) (fn : CheckedFunction) (setup : Array Stmt) (p : Partition) :=
  ∃ bind_ ann value root member ty,
    Stmt.bind bind_ ann value ∈ setup ∧
    (value = .field (.name root) member ∨ ∃ convert, value = .call convert #[.field (.name root) member]) ∧
    origin fn p.extent = some bind_.toSite.key ∧ member.text = "len" ∧
    ParentRoot fn root ∧ origin fn root = origin fn p.root ∧
    (fn.exprs[value.site.key]?).bind ExprInfo.conversion? = some ty ∧ (types.domain ty).isSome ∧
    Fixed fn bind_ setup

private def declaration (k : Nat × Nat) : Stmt → Option (Token × Expr)
  | .bind t _ e => if t.toSite.key == k then some (t,e) else none
  | _ => none

private theorem declares {setup : Array Stmt}
    (hit : setup.findSome? (declaration k) = some (name,value)) :
    ∃ ann, Stmt.bind name ann value ∈ setup ∧ name.toSite.key = k := by
  obtain ⟨xs,stmt,ys,all,one,_⟩ := Array.findSome?_eq_some_iff.mp hit
  have present : stmt ∈ setup := by simp [all]
  unfold declaration at one
  split at one <;> try contradiction
  split at one <;> cases one
  exact ⟨_,present,by simpa using ‹(_ == k) = true›⟩

private theorem input_form (hit : extentInput? value = some arg) :
    value = arg ∨ ∃ convert, value = .call convert #[arg] := by
  unfold extentInput? at hit
  split at hit
  · rename_i convert args
    exact .inr ⟨convert, by rw [(single_iff ..).mp hit]⟩
  · exact .inl (Option.some.inj hit)

theorem sized (ok : checkExtent types fn setup p = .ok ()) : Sized types fn setup p := by
  unfold checkExtent at ok
  repeat' first
    | (cases ok; done)
    | split at ok
    | simp only [pure_bind] at ok
  rename_i _ k src _ witness hit _ root field one length _ ty cast typed
  obtain ⟨name,value⟩ := witness
  obtain ⟨ann,mem,id⟩ := declares hit
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at typed length
  exact ⟨name,ann,value,root,field,ty,mem,input_form one,id ▸ src,length.1.1,
    incoming_iff.mp length.1.2,length.2,cast,typed.1,unchanged typed.2⟩

end ViveProofs.Scheduling.Scope.Windows
