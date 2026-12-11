-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Recovery.Saved
import ViveProofs.Packages.Codec.Memo.Packets

namespace ViveProofs.Packages.Codec.Recovery
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (Product Body cacheEntry publishRow InputKey packageMemo preparedSource describeMember selected_graph)
open Vive.Compiler.Package.MemoFile (Contents)
open Memo (OutputRow publication)
open Cost.Cache (Request Job Saved)
open Diagnostics.Cache (key)

def Original (saved : Std.HashMap String Vive.Compiler.Package.Previous) (batch : Admission.Bodies) (row : OutputRow) :=
  ∃ b q hidden, Except.ok b ∈ batch.resolved ∧ Physical batch b q ∧
    row.entry.1 = q.decl.name ∧ row.entry.2.toSavedFrame = Packages.Memo.frame q ∧
    row.entry.2.key.encode = (InputKey.logical (key batch b)).compress ∧
    row.worker.body = some (Body.pack (Publication.markBody hidden q)) ∧
    (row.header.omitBody → ∃ prev, saved[row.entry.1]? = some prev ∧ row.entry.2.key = prev.key)

private theorem zipped {f : α → β} {g : α → γ} {h : β → γ → δ} (xs : List α) :
    (xs.map f).zipWith h (xs.map g) = xs.map (fun x => h (f x) (g x)) := by
  induction xs <;> simp_all

private theorem paired (xs : List Admission.Row) (save : Admission.Row → Vive.Compiler.Package.MemoFile.Entry)
    (print : Admission.Row → Vive.Compiler.Package.Member) {p : Product}
    (stored_ : p.cache = xs.map save) (visible : p.image.members = xs.map print)
    (hit : x ∈ publication p c inc) :
    ∃ r ∈ xs, x.entry = save r ∧ x.worker = print r ∧ x.header = Memo.prepare p c inc x.entry x.worker := by
  unfold publication Memo.outputRows at hit
  rw [stored_,visible,zipped] at hit
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp hit
  exact ⟨r,m,rfl,rfl,rfl⟩

private theorem hit {p : Product} {xs : List Admission.Row} (unique : (xs.map Packages.Memo.identityOf).Nodup)
    (flags : p.reused = (xs.filter (·.reused)).map Packages.Memo.identityOf)
    (here : v ∈ xs) (stored_ : Packages.Memo.identityOf v ∈ p.reused) : v.reused := by
  rw [flags] at stored_
  obtain ⟨candidate,found,eq⟩ := List.mem_map.mp stored_
  obtain ⟨mem,yes⟩ := List.mem_filter.mp found
  have ident := findDecl?_named unique mem
  rw [eq,findDecl?_named unique here] at ident
  cases Option.some.inj ident
  exact yes

/-- Each emitted line belongs to a specific input of the public
    source producer, still available even when its older body is used. -/
theorem producer {r : Request} {c : Contents} (fixed_ : Memo.Frozen c)
    (keeps : Preserves f) (decl : Packages.Memo.Refines f) (run : r.produce c.previous.toList f = .ok product) :
    ∃ j, r.prepare = .ok j ∧ ∀ x ∈ publication product c inc,
      Original (.ofList c.previous.toList) j.batch x := by
  obtain ⟨u,merged,more⟩ := Result.bind_ok run
  obtain ⟨⟨source_,headers⟩,parsed,more⟩ := Result.bind_ok more
  obtain ⟨env,imports,more⟩ := Result.bind_ok more
  obtain ⟨s,safe,done⟩ := Result.bind_ok more
  obtain ⟨b,bound,values⟩ := Cost.Cache.prepared_rows safe
  let prog := preparedSource source_.program u r.dataSymbols r.origins r.edits
  let saved := Cost.Cache.savedRows c.previous.toList r.memoRecords prog.records
  let j : Job := ⟨r.identity,prog,env,b,r.memoRecords⟩
  have ready : r.prepare = .ok j := by
    unfold Request.prepare
    rw [merged]; simp only [bind,Except.bind]
    rw [parsed]; simp only [imports]
    change (do let b ← Admission.bindBodies prog false env (some (packageMemo r.identity {} Cost.Cache.plain)); return Job.mk r.identity prog env b r.memoRecords) = _
    rw [Cost.Cache.binds] at bound
    rw [bound]; rfl
  obtain ⟨describe,ok,rest⟩ := Result.bind_ok done
  obtain ⟨_,_,finished⟩ := Result.bind_ok rest
  simp only [Vive.Compiler.Package.publicationRows_eq] at finished
  let print := publishRow describe r.hidden s.requirements
  have frames : product.cache = s.rows.map (cacheEntry saved) := by cases finished; rfl
  have bodies : product.image.members = s.rows.map print := by cases finished; rfl
  have flags : product.reused = (s.rows.filter (·.reused)).map Packages.Memo.identityOf := by cases finished; rfl
  have ordered := (Packages.Memo.issued decl _ _).checked safe
  have unique : (s.rows.map Packages.Memo.identityOf).Nodup := by
    have seen := ordered.unique
    simp only [Packages.Memo.headers,Packages.Memo.localHeaders,List.map_append,List.map_map] at seen
    exact (List.pairwise_append.mp seen).1
  unfold describeMember at ok
  rw [selected_graph safe] at ok
  obtain ⟨graph,_,good⟩ := Publication.described ok
  refine ⟨j,ready,?_⟩
  intro x member_
  obtain ⟨v,present,e,m,h⟩ := paired s.rows _ _ frames bodies member_
  have pub := Publication.marked (snap:=s) (hidden:=r.hidden) (row:=v) good
  obtain ⟨⟨sig,read_⟩,seen,row⟩ := Result.mapM_produced values present
  have source := (List.of_mem_zip seen).2
  cases read_ with
  | error _ => contradiction
  | ok raw =>
    obtain ⟨keys,phys⟩ := cached keeps row
    have bytes := encoded (stored fixed_) row
    have input : v.inputs.decl.name = v.member.checked.decl.name := by rw [keys,phys.decl];rfl
    refine ⟨raw,v.member.checked,r.hidden.contains v.member.signature.name,source,phys,?_,?_,?_,?_,?_⟩
    · rw [e];rfl
    · rw [e];rfl
    · rw [e,bytes,keys];rfl
    · rw [m];exact pub.body
    · intro defer
      rw [h] at defer
      have name := (Memo.skipped defer).2.1
      rw [e] at name
      change v.member.checked.decl.name ∈ product.reused at name
      rw [(ordered.members _ present).name] at name
      have was := hit unique flags present name
      obtain ⟨prior,found,key_⟩ := same_key row was
      rw [input] at found
      rw [e]
      exact ⟨prior,found,key_⟩

end ViveProofs.Packages.Codec.Recovery
