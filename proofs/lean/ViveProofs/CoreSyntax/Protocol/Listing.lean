-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Endpoints

/-! The two prefixed protocol markers and channel endpoints form
    disjoint parts of a signature. Any permutation of the requested
    markers denotes the same authorities. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Std (Library)
open Vive.Std.GrantSyntax (extract markers splitRights)
open Vive.Channel (Rights)
open Header (bind_iff)

private theorem endpoints_outside (r : Rights) :
    Outside "@pub:" (endpointWords r) ∧ Outside "@txn:" (endpointWords r) := by
  have test (m : String) (a : "@tx".startsWith m = false) (b : "@rx".startsWith m = false) :
      Outside m (endpointWords r) := by
    cases r with
    | mk tx rx => cases tx <;> cases rx <;> simp [Outside,endpointWords,a,b]
  exact ⟨test _ rfl rfl,test _ rfl rfl⟩

private theorem not_pub (s : String) : ("@txn:"++s).startsWith "@pub:" = false := by
  apply Bool.eq_false_iff.mpr
  intro present
  obtain ⟨_,e⟩ := (Text.startsWith_iff _ _).mp present
  change '@'::'t'::_ = '@'::'p'::_ at e
  exact absurd (List.cons.inj (List.cons.inj e).2).1 (by decide)

private theorem separate (r : Rights) (txn : Option String) : Outside "@pub:" (endpointWords r ++ tagged "@txn:" txn) := by
  intro w mem
  rcases List.mem_append.mp mem with end_ | tx
  · exact (endpoints_outside r).1 _ end_
  · obtain ⟨s,_,rfl⟩ := List.mem_map.mp tx
    exact not_pub s

private theorem swap (r : Rights) (p t : Option String) :
    (listing r p t).Perm (endpointWords r ++ tagged "@txn:" t ++ tagged "@pub:" p) := by
  simp only [listing,List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

private theorem two : markers imports words = .ok (slots,pub,txn) ↔
    ∃ xs ys, extract imports .publication "@pub:" words = .ok (xs,pub) ∧
      extract imports .transaction "@txn:" xs = .ok (ys,txn) ∧ pad ys = slots := by
  simp only [markers,bind_iff,pure,Except.pure,Except.ok.injEq,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ⟨xs,_,p,ys,_,t,e,rfl,rfl⟩; exact ⟨xs,ys,p,t,e⟩
  · rintro ⟨xs,ys,p,t,e⟩; exact ⟨xs,_,p,ys,_,t,e,rfl,rfl⟩

theorem Only.extracted (h : Only ws) (ok : extract imports lib tag ws = .ok (xs,s)) : Only xs := by
  rw [(extract_iff.mp ok).2.1]
  exact h.rest tag

def Reads (imports : List Library) (words slots : List String) (ends : Rights) (pub txn : Option String) :=
  ∃ rest, markers imports words = .ok (rest,pub,txn) ∧ splitRights imports rest = .ok (slots,ends)

theorem reads_iff (only : Only ws) :
    Reads imports ws slots r p t ↔ slots = [] ∧ ws.Perm (listing r p t) ∧ Available imports r p t := by
  constructor
  · rintro ⟨_,which,read⟩
    obtain ⟨xs,ys,pub,txn,rfl⟩ := two.mp which
    obtain ⟨first,pi⟩ := assemble pub
    obtain ⟨second,ti⟩ := assemble txn
    obtain ⟨no,order,ci⟩ := (endpoints_iff ((only.extracted pub).extracted txn)).mp read
    have suffix := second.trans (order.append_right _)
    exact ⟨no,(first.trans (suffix.append_right _)).trans (swap r p t).symm,ci,pi,ti⟩
  · rintro ⟨rfl,order,ci,pi,ti⟩
    obtain ⟨xs,pu,rem⟩ := detach (order.trans (swap r p t)) (separate r t) pi
    obtain ⟨ys,tx,ends⟩ := detach rem (endpoints_outside r).2 ti
    exact ⟨_,two.mpr ⟨_,_,pu,tx,rfl⟩,(endpoints_iff ((only.extracted pu).extracted tx)).mpr ⟨rfl,ends,ci⟩⟩

theorem only_listing (r : Rights) (p t : Option String) : Only (listing r p t) := by
  have base : Only (endpointWords r) := by
    have a : "@tx".startsWith "@" := (Text.startsWith_iff ..).mpr ⟨_,rfl⟩
    have b : "@rx".startsWith "@" := (Text.startsWith_iff ..).mpr ⟨_,rfl⟩
    cases r with
    | mk tx rx => cases tx <;> cases rx <;> simp [Only,endpointWords,a,b]
  intro w h
  simp only [listing,List.mem_append,tagged,List.mem_map] at h
  rcases h with (here | ⟨_,_,rfl⟩) | ⟨_,_,rfl⟩
  · exact base _ here
  all_goals exact (Text.startsWith_iff ..).mpr ⟨_,rfl⟩

end ViveProofs.CoreSyntax.Protocol

