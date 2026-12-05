-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Memo.Frame
import ViveProofs.Packages.Memo

namespace ViveProofs.Packages.Codec.Memo
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (SavedFrame Previous packageMemo refineMember)
open Vive.Compiler.Package.MemoFile (Entry)
open Admission (Bodies Body Row BoundBodies)
open Diagnostics.Cache (obtainProc restored)
open Cost.Cache (payload retained recreate Refine Saved Keeps)

theorem ordinary : Keeps (refineMember surface rules) := by
  intro q names r ran
  unfold refineMember at ran
  repeat' first | split at ran | obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  all_goals cases Except.ok.inj ran; exact ⟨rfl,rfl⟩

private theorem recreated (c : Bodies) (b : Body) (p : Cost.Cache.Payload) :
    payload (recreate c b p) = p := by
  unfold payload recreate CheckedProc.ofCode CheckedProc.ofFrame CheckedProc.occupied CheckedProc.unwind
  rcases p with ⟨u,m,f⟩
  simp [Array.map_map,Function.comp_def]

open Packages.Memo (frame)

private theorem retained_frame (eq : payload q = retained old) : frame q = old.toSavedFrame :=
  congrArg (fun (p : Cost.Cache.Payload) => (⟨p.unwind,p.occupied,p.forgets⟩ : SavedFrame)) eq

def Captured (saved : Saved) (r : Row) :=
  r.reused → ∃ p, saved.frames[r.member.checked.decl.name]? = some p ∧ frame r.member.checked = p.toSavedFrame

private theorem single {c : Bodies} {b : Body} (preserved : Keeps f)
    (done : c.cached (packageMemo identity saved f) sig (.ok b) = .ok row) :
    Captured saved row := by
  rw [Cost.Cache.issued] at done
  cases ok : Cost.Cache.refined c saved f b with
  | error e => rw [ok] at done; contradiction
  | ok q =>
    rw [ok] at done
    cases done
    intro yes
    change (restored c (packageMemo "" saved f) b).isSome at yes
    change ∃ p, saved.frames[q.decl.name]? = some p ∧ frame q = p.toSavedFrame
    obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨prior,get,ran⟩ := Result.bind_ok ok
    unfold obtainProc at get
    rw [hit] at get
    cases get
    obtain ⟨n,e⟩ := preserved _ _ _ ran
    obtain ⟨prev,found,rfl⟩ := Cost.Cache.restore_source hit
    rw [n]
    exact ⟨prev,found,retained_frame (e.trans (recreated ..))⟩

theorem snapshot (preserved : Keeps f)
    (checked : checkPackage p deps (packageMemo identity saved f) = .ok s)
    (seen : r ∈ s.rows) : Captured saved r := by
  obtain ⟨b,_,ran⟩ := Cost.Cache.prepared_rows checked
  obtain ⟨⟨d,read_⟩,_,got⟩ := Result.mapM_produced ran seen
  cases read_ with
  | error _ => contradiction
  | ok _ => exact single preserved got

open Vive.Compiler.Package (Product admit)
open Packages.Memo (Refines identityOf)

def Carries (old : List Entry) (proc : Product) :=
  ∀ n p, (n,p) ∈ proc.cache → n ∈ proc.reused →
    ∃ prev, (Std.HashMap.ofList old)[n]? = some prev ∧ p.toSavedFrame = prev.toSavedFrame

/-- A reused name in the public producer identifies the saved frame
    supplying that row. This holds even for a preloaded memo. -/
theorem carries (decls : Refines f) (preserved : Keeps f)
    (done : admit identity modules deps old origins hidden f edits symbols = .ok product) : Carries old.rows product := by
  obtain ⟨_,_,_,_,s,_,_,_,_,_,ok,ordered,report,_⟩ := Packages.Memo.admitted decls done
  have unique : (s.rows.map identityOf).Nodup := report.published ▸ (Packages.Memo.coherent decls done).1
  intro n p pair reused
  obtain ⟨r,seen,key,yes⟩ := report.reused_iff.mp reused
  have m : (n,p.toSavedFrame) ∈ product.cache.map (fun v => (v.1,v.2.toSavedFrame)) := List.mem_map.mpr ⟨(n,p),pair,rfl⟩
  rw [report.frames] at m
  obtain ⟨row,hit,eq⟩ := List.mem_map.mp m
  obtain ⟨name,saved⟩ := Prod.mk.inj eq
  have who := findDecl?_named unique hit
  rw [name,←key,findDecl?_named unique seen] at who
  cases Option.some.inj who
  obtain ⟨q,get,stored_⟩ := snapshot preserved ok seen yes
  rw [(ordered.members _ seen).name] at get
  exact ⟨q,key ▸ get,saved.symm.trans stored_⟩

end ViveProofs.Packages.Codec.Memo
