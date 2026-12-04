-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Physical.Expansion

/-! The promise at a public physical symbol comes from exactly one
    registered header. An implementation can supply this bound at
    its declaration or inherit it along a matching physical edge. -/
namespace ViveProofs.Effects.Package.Grants
open Vive.Surface Vive.Surface.Package
open Resolve (Declarations)

def Promise (s : Scope) (symbol : String) (tokens : Array Token) :=
  ∃ m n hdr, Known s m ∧ m.members[n]? = some hdr ∧ hdr.public ∧ symbol = key m n ∧ tokens = hdr.effects

theorem Promise.here {n : String} (known : Known s m) (slot : m.members[n]? = some f) (vis : f.public) :
    Promise s (key m n) f.effects := ⟨m,n,f,known,slot,vis,rfl,rfl⟩

theorem Promise.unique (p : Promise s k xs) (r : Promise s k ys) : xs = ys := by
  obtain ⟨_,_,_,seen,slot,_,rfl,rfl⟩ := p
  obtain ⟨_,_,_,other,hit,_,addr,rfl⟩ := r
  obtain ⟨rfl,rfl⟩ := same seen other addr
  cases Option.some.inj (slot.symm.trans hit)
  rfl

inductive Matches (s : Scope) (f : FunctionDecl) (tokens : Array Token) : Prop where
  | declared (same : f.effects.getD #[] = tokens) (present : Forward.Terminal f ∨ f.effects.isSome)
  | inherited (call : f.body = .forwarding t bs) (omitted : f.effects = none) (target : Promise s t.text tokens)

def Table (s : Scope) (ds : Declarations) := ∀ n f xs, Promise s n xs → (ds.get! n).decl.value = .function f → Matches s f xs

theorem Table.authority (tbl : Table s ds) (path : Forward.Authority ds n k f) (claim : Promise s n xs) :
    f.effects.getD #[] = xs := by
  induction path with
  | supplied decl yes =>
    cases tbl _ _ _ claim decl with
    | declared same _ => exact same
    | inherited _ none_ _ => simp [none_] at yes
  | leaf decl plain =>
    cases tbl _ _ _ claim decl with
    | declared same _ => exact same
    | inherited edge _ _ => exact (plain _ _ edge).elim
  | alias decl link free _ ih =>
    cases tbl _ _ _ claim decl with
    | declared _ earlier =>
      rcases earlier with plain|ann
      · exact (plain _ _ link).elim
      · simp [free] at ann
    | inherited body _ next =>
      obtain ⟨rfl,_⟩ := FunctionBody.forwarding.inj (link.symm.trans body)
      exact ih next

theorem Table.resolved (tbl : Table s ds) (path : Forward.Resolves (.shared contracts) ds n g) (claim : Promise s n xs) :
    g.effects.getD #[] = xs := by
  obtain ⟨_,_,src,grant⟩ := path.authority
  rw [grant,tbl.authority src claim]

def Agreed (s : Scope) (units : Forwarding.Units) := ∀ p d f xs, Physical.Present units p d → d.value = .function f →
  Promise s d.name.text xs → Matches s f xs

theorem Agreed.table (h : Agreed s units) (coh : Coherent s) (load : Forwarding.declarations units s = .ok ds) : Table s ds := by
  intro n f xs claim slot
  rcases Physical.original load slot with ⟨a,hit,raw⟩ | ⟨⟨m,label⟩,inc,_,eq,_,eff,_⟩
  · obtain ⟨seen,name⟩ := Physical.local_source hit
    obtain ⟨file,u,mem,d,at_,rfl⟩ := Physical.entries_iff.mp seen
    exact h _ _ _ _ ⟨u,mem,at_⟩ raw (name ▸ claim)
  obtain ⟨⟨k,found⟩,_⟩ := Physical.imported_iff.mp inc
  rw [coh.origin k m found] at found
  obtain ⟨v,key_,hdr,known,hit,_,rfl,rfl⟩ := claim
  obtain ⟨rfl,rfl⟩ := same found known eq
  simp [Std.HashMap.getElem!_eq_getD_default,Std.HashMap.getD_eq_getD_getElem?,hit] at eff
  exact .declared (by simp [eff]) (.inr (by simp [eff]))

end ViveProofs.Effects.Package.Grants
