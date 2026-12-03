-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Resolve.Contracts
import Vive.Core.Result

/-! S-EFFECT-001 for forwarding. A successful expansion follows a
    finite alias chain to a concrete result contract. Ordinary aliases
    also inherit that contract's effect annotation. -/
namespace ViveProofs.Effects.Forward
open Vive.Surface Vive.Surface.Resolve
open Vive.Core.Result (bind_ok)

def Terminal (fn : FunctionDecl) := ∀ t bs, fn.body ≠ .forwarding t bs

def Inherits (source target : FunctionDecl) :=
  source.result = target.result ∧ source.effects = target.effects

def CallsAt (fn : FunctionDecl) (site : Site) (target : Token) :=
  ∃ args, fn.body = .statements #[.ret site (some (.call target args))]

def Projects (policy : ForwardPolicy) (alias target output : FunctionDecl) :=
  output.result = target.result ∧ output.effects = policy.effects alias target

theorem applied (ok : applyForward policy ds a f target bindings base = .ok fn) :
    Projects policy f base fn ∧ CallsAt fn a.decl.name.toSite target ∧ fn.typeParameters = f.typeParameters ∧
      fn.implementationEffects = f.implementationEffects := by
  unfold applyForward at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨⟨params,args⟩,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  exact ⟨⟨rfl,rfl⟩,⟨_,rfl⟩,rfl,rfl⟩

inductive Resolves (policy : ForwardPolicy) (ds : Declarations) : String → FunctionDecl → Prop where
  | direct (found : (ds.get! n).decl.value = .function f) (done_ : Terminal f) : Resolves policy ds n f
  | next (found : (ds.get! n).decl.value = .function alias)
      (link : alias.body = .forwarding t bs) (tail : Resolves policy ds t.text target)
      (made : applyForward policy ds (ds.get! n) alias t bs target = .ok fn) : Resolves policy ds n fn

theorem Resolves.member (r : Resolves policy ds n fn) : n ∈ ds := by
  cases r with
  | direct found _ | next found _ _ _ => exact hasFunction found

theorem Resolves.procedure (r : Resolves policy ds n fn) :
    ∃ source, (ds.get! n).decl.value = .function source ∧ fn.typeParameters = source.typeParameters := by
  cases r with
  | direct h _ => exact ⟨_,h,rfl⟩
  | next h _ _ made => exact ⟨_,h,(applied made).2.2.1⟩

def Records (policy : ForwardPolicy) (ds : Declarations) (s : ForwardState) :=
  ∀ n fn, s.resolved[n]? = some fn → Resolves policy ds n fn

def Extends (initial final : ForwardState) :=
  ∀ (n : String) f, initial.resolved[n]? = some f → final.resolved[n]? = some f

def Alias (ds : Declarations) (key : String) := ∃ alias t bs,
  (ds.get! key).decl.value = .function alias ∧ alias.body = .forwarding t bs

structure Checked (policy : ForwardPolicy) (ds : Declarations) (key : String) (fn : FunctionDecl)
    (initial final : ForwardState) : Prop where
  valid : Resolves policy ds key fn
  records : Records policy ds final
  extends_ : Extends initial final
  restored : ∀ n, final.active.contains n = initial.active.contains n
  stored : Alias ds key → final.resolved[key]? = some fn
  writes : ∀ k ∈ final.resolved, k ∈ initial.resolved ∨ Alias ds k

theorem checked (start : Records policy ds st) (ok : resolveForward policy ds n st = .ok (fn,out)) :
    Checked policy ds n fn st out := by
  induction n,st using resolveForward.induct policy ds generalizing fn out with
  | case1 name st f hit _ =>
    rw [resolveForward,hit] at ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
    exact ⟨start _ _ hit,start,fun _ _ => id,fun _ => rfl,fun _ => hit,fun _ m => .inl m⟩
  | case2 name st fresh ih =>
    have miss : st.resolved[name]? = none := by
      cases h : st.resolved[name]? with
      | none => rfl
      | some f => exact (fresh f h).elim
    rw [resolveForward,miss] at ok
    dsimp only at ok
    split at ok
    · rename_i f has
      obtain ⟨_,_,ok⟩ := bind_ok ok
      split at ok
      · rename_i target bs alias
        split at ok
        · contradiction
        rename_i idle
        obtain ⟨⟨next,s⟩,called,ok⟩ := bind_ok ok
        obtain ⟨ready,filled,ok⟩ := bind_ok ok
        obtain ⟨linked,seen,extended,restored,_,writes⟩ := ih _ has _ idle start called
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
        have typed : Resolves policy ds name ready := .next has alias linked filled
        refine ⟨typed,?_,?_,?_,fun _ => by simp,?_⟩
        · intro n fn read
          by_cases eq : name = n
          · subst n
            simp at read; cases read
            exact typed
          · exact seen n fn (by simpa [Std.HashMap.getElem?_insert,eq] using read)
        · intro n fn read
          by_cases eq : name = n
          · subst n; rw [miss] at read; contradiction
          · simpa [Std.HashMap.getElem?_insert,eq] using extended n fn read
        · intro n
          simp only [Std.HashSet.contains_erase,restored,Std.HashSet.contains_insert]
          by_cases eq : name = n
          · subst n; simp [idle]
          · have miss : (name == n) = false := by simpa using eq
            have rev : (n == name) = false := by simpa using Ne.symm eq
            simp [miss,rev]
        · intro k present
          rcases Std.HashMap.mem_insert.mp present with new_|old
          · cases beq_iff_eq.mp new_
            exact .inr ⟨f,target,bs,has,alias⟩
          · exact writes k old
      · rename_i terminal
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
        refine ⟨.direct has terminal,start,fun _ _ => id,fun _ => rfl,?_,fun _ m => .inl m⟩
        rintro ⟨_,_,_,other,route⟩
        cases DeclValue.function.inj (has.symm.trans other)
        exact (terminal _ _ route).elim
    · contradiction

/-- A forward points to its immediate target. -/
def Depends (ds : Declarations) (target name : String) :=
  ∃ f t bs, (ds.get! name).decl.value = .function f ∧ f.body = .forwarding t bs ∧ t.text = target

abbrev Below (ds : Declarations) := Relation.TransGen (Depends ds)

theorem Resolves.unique (a : Resolves policy ds n f) (b : Resolves policy ds n g) : f = g := by
  induction a generalizing g with
  | direct h no =>
    cases b with
    | direct other _ => exact DeclValue.function.inj (h.symm.trans other)
    | next other forward _ _ =>
      cases DeclValue.function.inj (h.symm.trans other)
      exact (no _ _ forward).elim
  | next h route _ made ih =>
    cases b with
    | direct other no =>
      cases DeclValue.function.inj (h.symm.trans other)
      exact (no _ _ route).elim
    | next other alias target ready =>
      cases DeclValue.function.inj (h.symm.trans other)
      obtain ⟨rfl,rfl⟩ := FunctionBody.forwarding.inj (route.symm.trans alias)
      rw [← ih target] at ready
      exact Except.ok.inj (made.symm.trans ready)

theorem Resolves.accessible (valid : Resolves policy ds n f) : Acc (Depends ds) n := by
  induction valid with
  | direct h no =>
    constructor
    rintro _ ⟨_,_,_,other,route,_⟩
    cases DeclValue.function.inj (h.symm.trans other)
    exact (no _ _ route).elim
  | next h route _ _ ih =>
    constructor
    rintro _ ⟨_,_,_,other,link,rfl⟩
    cases DeclValue.function.inj (h.symm.trans other)
    obtain ⟨rfl,rfl⟩ := FunctionBody.forwarding.inj (route.symm.trans link)
    exact ih

private theorem irrefl (h : Acc r n) : ¬r n n := by
  induction h with
  | intro n _ ih => intro cycle; exact ih n cycle cycle

/-- A successful chain ends at a non-forwarding declaration. Derived
    signatures copy its optional annotation, preserving explicit emptiness. -/
theorem Resolves.trace (resolved : Resolves policy ds name f) :
    ∃ leaf target, (leaf = name ∨ Below ds leaf name) ∧ leaf ∈ ds ∧
      (ds.get! leaf).decl.value = .function target ∧ Terminal target ∧ f.result = target.result ∧
      (policy = .derived → f.effects = target.effects) := by
  induction resolved with
  | direct found terminal =>
    exact ⟨_,_,.inl rfl,hasFunction found,found,terminal,rfl,fun _ => rfl⟩
  | next found alias target made ih =>
    obtain ⟨leaf,base,path,member,decl,final_,res,eff⟩ := ih
    obtain ⟨⟨res',eff'⟩,_⟩ := applied made
    refine ⟨leaf,base,.inr ?_,member,decl,final_,res'.trans res,?_⟩
    · rcases path with rfl | path
      · exact .single ⟨_,_,_,found,alias,rfl⟩
      · exact path.tail ⟨_,_,_,found,alias,rfl⟩
    · rintro rfl
      exact eff'.trans (eff rfl)

theorem Resolves.origin (resolved : Resolves .derived ds name f) :
    ∃ leaf target, (leaf = name ∨ Below ds leaf name) ∧ leaf ∈ ds ∧
      (ds.get! leaf).decl.value = .function target ∧ Terminal target ∧ Inherits f target :=
  let ⟨leaf,target,path,mem,shape,term,ret,eff⟩ := resolved.trace
  ⟨leaf,target,path,mem,shape,term,ret,eff rfl⟩

theorem Resolves.action (resolved : Resolves policy ds n f)
    (source : (ds.get! n).decl.value = .function alias) (link : alias.body = .forwarding t bs) :
    ∃ target, Resolves policy ds t.text target ∧ applyForward policy ds (ds.get! n) alias t bs target = .ok f := by
  cases resolved with
  | direct found no =>
    cases DeclValue.function.inj (found.symm.trans source)
    exact (no _ _ link).elim
  | next found route target made =>
    cases DeclValue.function.inj (found.symm.trans source)
    obtain ⟨rfl,rfl⟩ := FunctionBody.forwarding.inj (route.symm.trans link)
    exact ⟨_,target,made⟩

theorem Resolves.immediate (resolved : Resolves policy ds n f)
    (source : (ds.get! n).decl.value = .function alias) (link : alias.body = .forwarding t bs) :
    ∃ target, Resolves policy ds t.text target ∧ Projects policy alias target f ∧ CallsAt f (ds.get! n).decl.name.toSite t := by
  obtain ⟨_,target,made⟩ := resolved.action source link
  exact ⟨_,target,(applied made).1,(applied made).2.1⟩

private def Above (ds : Declarations) (n : String) (active : Std.HashSet String) :=
  ∀ a ∈ active, Below ds n a

private theorem complete (exists_ : Resolves policy ds n fn) (start : Records policy ds st) (active : Above ds n st.active) :
    ∃ out, resolveForward policy ds n st = .ok (fn,out) := by
  induction exists_ generalizing st with
  | @direct n fn found terminal =>
    cases hit : st.resolved[n]? with
    | some f =>
      have eq := (start _ _ hit).unique (.direct found terminal)
      subst f
      exact ⟨st, by rw [resolveForward,hit]; rfl⟩
    | none =>
      refine ⟨st,?_⟩
      rw [resolveForward,hit]
      dsimp only
      rw [found]
      simp only [bind,Except.bind,pure,Except.pure]
      split
      · rename_i h; exact (terminal _ _ h).elim
      · rfl
  | @next n f t bs target fn found route link made ih =>
    have rule := Resolves.next found route link made
    cases hit : st.resolved[n]? with
    | some f =>
      have eq := (start _ _ hit).unique rule
      subst f
      exact ⟨st,by rw [resolveForward,hit];rfl⟩
    | none =>
      have fresh : ¬ st.active.contains n := fun h =>
        irrefl rule.accessible.transGen (active n (Std.HashSet.mem_iff_contains.mpr h))
      have edge : Below ds t.text n := .single ⟨_,_,_,found,route,rfl⟩
      have nested : Above ds t.text (st.active.insert n) := by
        intro a mem
        rcases Std.HashSet.mem_insert.mp mem with eq | old
        · cases eq_of_beq eq; exact edge
        · exact edge.trans (active _ old)
      obtain ⟨next,done⟩ := ih (st := {st with active := st.active.insert n}) start nested
      refine ⟨{next with resolved := next.resolved.insert n fn,active := next.active.erase n},?_⟩
      rw [resolveForward,hit]
      dsimp only
      rw [found]
      simp only [route,fresh,done,made,bind,Except.bind,pure,Except.pure,Bool.false_eq_true,dite_false]

theorem initial : Records policy ds {} := by simp [Records]

def Idle (s : ForwardState) := ∀ n, ¬ s.active.contains n

theorem Idle.resolve (idle : Idle st) (h : Records policy ds st) (res : Resolves policy ds n f) :
    ∃ out, resolveForward policy ds n st = .ok (f,out) :=
  complete res h fun k mem => (idle k (Std.HashSet.mem_iff_contains.mp mem)).elim

theorem Checked.idle (c : Checked policy ds n f st out) (idle : Idle st) : Idle out := fun k => by
  rw [c.restored]; exact idle k

/-- Exact decision for a fresh forward resolution. Validation of each
    signature, its bound literal arguments and its result name is required. -/
theorem resolve_iff :
    (∃ out, resolveForward policy ds n {} = .ok (fn,out)) ↔ Resolves policy ds n fn := by
  constructor
  · rintro ⟨_,ok⟩; exact (checked initial ok).valid
  · intro h; exact complete h initial (by simp [Above])

theorem cycle (path : Below ds n n) : ∃ reason, resolveForward policy ds n {} = .error reason := by
  cases hit : resolveForward policy ds n {} with
  | error e => exact ⟨e,rfl⟩
  | ok out =>
    obtain ⟨f,s⟩ := out
    exact (irrefl (checked initial hit).valid.accessible.transGen path).elim

end ViveProofs.Effects.Forward
