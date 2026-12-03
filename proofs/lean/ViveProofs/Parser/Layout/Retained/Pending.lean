-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Retained.Dispatch

/-! A mixed module's syntax is stored by the exact site of its
    declaration. Selection reaches either that declaration or a
    generated helper retaining the same body. -/
namespace ViveProofs.Parser.Layout.Retained
open Vive.Compiler.Correspondence
open Vive.Core (declaredProc)
open Vive.Core.Result (bind_ok)
open Vive.Surface.Frame (Pending)

def site (d : Vive.Source.Declaration) := (d.header.number,d.header.column)

structure Installed (unit : Pending) (owner : Frame.Source) : Prop where
  present : owner.declaration ∈ unit.unit.declarations.toList
  lookup : unit.bodies[site owner.declaration]? = some owner.body
  original : owner.enclosing = none
  plain : owner.slice? = none
  signature : ∃ d sig, owner.declaration.procedure = some d ∧ declaredProc d.name = .ok sig ∧
    owner.params = sig.params ∧ (Flat d.frame → owner.signature = d.frame)

private def Raw (unit : Pending) (owner : Frame.Source) :=
  Installed unit owner ∧ ∀ d, owner.declaration.procedure = some d → owner.signature = d.frame

private theorem install (h : Raw unit source) (k : Bound source owner) : Installed unit owner := by
  obtain ⟨⟨mem,stored,orig,plain,d,sig,proc,ref,args,_⟩,exact_⟩ := h
  refine ⟨by rw [k.decl]; exact mem, by rw [k.decl,k.body]; exact stored, k.enclosing.trans orig,
    k.slice.trans plain,d,sig,by rw [k.decl]; exact proc,ref,k.params.trans args,?_⟩
  intro flat
  have eq := exact_ d proc
  rw [←eq] at flat
  exact (k.signature flat).trans eq

def Named (owner : Frame.Source) (proc : String) :=
  ∃ d sig, owner.declaration.procedure = some d ∧ declaredProc d.name = .ok sig ∧ owner.resolve sig.name = some proc

def Registered (unit : Pending) (file proc : String) (worker : Frame.Source) :=
  ∃ owner, Installed unit owner ∧
    ((bare worker = owner ∧ Named owner proc) ∨ Helper file proc owner (bare worker))

theorem Registered.source (h : Registered unit file proc s) :
    ∃ d ∈ unit.unit.declarations.toList, unit.bodies[site d]? = some s.body ∧
      (s.enclosing.map Prod.fst).getD s.declaration = d := by
  rcases h with ⟨owner,installed,⟨same,name⟩ | helper⟩
  · subst owner
    have original : s.enclosing = none := installed.original
    exact ⟨s.declaration,installed.present,installed.lookup,by simp [original]⟩
  · obtain ⟨body,enclosing,_⟩ := helper.body
    change s.enclosing = _ at enclosing
    change s.body = _ at body
    exact ⟨owner.declaration,installed.present,by rw [body]; exact installed.lookup,by simp [enclosing]⟩

private def Chosen (unit : Pending) (file proc : String) (out : Option (Option Authored)) :=
  ∀ worker, out = some (some (.framed worker)) → Registered unit file proc worker

private def Inventory (unit : Pending) (file proc : String) (out : Option (Option Authored)) (scopes : List Frame.Source) :=
  Chosen unit file proc out ∧ ∀ src ∈ scopes, Raw unit src

theorem registered (ok : frameSource schemas env unit file proc types resolve = .ok (some (.framed s))) :
    Registered unit file proc s := by
  unfold frameSource at ok
  obtain ⟨r,collect,ok⟩ := bind_ok ok
  have inventory : Inventory unit file proc r.fst r.snd := by
    rw [←Array.forIn_toList] at collect
    refine each collect (fun r => Inventory unit file proc r.fst r.snd) (by simp [Inventory,Chosen]) ?_
    intro d mem prev kept step got
    dsimp only at got
    split at got
    · rename_i p proc_
      obtain ⟨sig,declared,got⟩ := bind_ok got
      split at got
      · rename_i body stored
        let raw : Frame.Source := {signature := p.frame,body,types,resolve,params := sig.params,declaration := d,environment := env}
        have valid : Raw unit raw := by
          refine ⟨⟨mem,stored,rfl,rfl,p,sig,proc_,declared,rfl,fun _ => rfl⟩,?_⟩
          intro d h
          cases Option.some.inj (proc_.symm.trans h)
          rfl
        split at got
        · rename_i named
          obtain ⟨owner,done,got⟩ := bind_ok got
          cases got
          have k : Bound raw owner := bound done
          have installed := install valid k
          refine ⟨?_,kept.2⟩
          intro s hit
          cases hit
          refine ⟨owner,installed,.inl ⟨bare_self installed.plain,p,sig,?_,declared,?_⟩⟩
          · rw [k.decl]; exact proc_
          · rw [k.resolve]; exact beq_iff_eq.mp named
        · obtain ⟨_,_,got⟩ := bind_ok got
          split at got
          · cases got
            exact ⟨by simp [Chosen,next],by
              intro src mem
              rcases List.mem_cons.mp mem with rfl | m
              · exact valid
              · exact kept.2 _ m⟩
          · cases got; exact ⟨by simp [Chosen,next],kept.2⟩
      · cases got; exact ⟨by simp [Chosen,next],kept.2⟩
    · cases got; exact ⟨by simp [Chosen,next],kept.2⟩
  dsimp only at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_ok ok
    obtain ⟨picked,select,ok⟩ := bind_ok ok
    have valid : Chosen unit file proc picked.fst := by
      refine each select (fun r => Chosen unit file proc r.fst) (by simp [Chosen]) ?_
      intro src mem _ _ step got
      obtain ⟨parent,done,got⟩ := bind_ok got
      obtain ⟨item,read,got⟩ := bind_ok got
      cases item with
      | none => cases got; simp [Chosen,next]
      | some child =>
        cases got
        intro worker hit
        cases hit
        obtain ⟨_,eq,helper⟩ := lifted_iff.mp read
        cases eq
        have installed := install (inventory.2 _ mem) (bound done)
        refine ⟨parent,installed,.inr ?_⟩
        have clean : worker.slice? = none := by cases helper; exact installed.plain
        rw [bare_self clean]
        exact helper
    split at ok
    · cases ok
    · rename_i selected pick
      cases ok
      exact valid _ pick
  · rename_i value chosen
    cases ok
    exact inventory.1 _ chosen

end ViveProofs.Parser.Layout.Retained
