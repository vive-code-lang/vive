-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Publication.Naming
import ViveProofs.Cost.Cache.Archive
import ViveProofs.Packages.Publication
import Vive.Core.Check.Declared.Signature

/-! Publication keeps the header and source position of each local
    callable. A worker with an issuer suffix is private. Other
    declaration symbols retain their site, and the publication's
    hidden set determines their exported visibility. -/
namespace ViveProofs.Packages.Publication.Naming
open Vive.Core
open Result
open CoreSyntax.Physical.Tables (WorkerName)
open Vive.Frontend (packageDeclarations)
open Vive.Compiler.Package (coalesce admit admissionProgram bindData bindDisposers preparedSource)
open Admission (bindBodies)

def Exposed (src : List Proc) (hidden : Std.HashSet String) (d : Proc) :=
  Private d ∨ (d.isPrivate = hidden.contains d.name ∧ WorkerName true d.name ∧ Public src d)

def Valid (d : Proc) := (Private d ∨ WorkerName true d.name) ∧ Typing.Signature.Header d

theorem parsed (ran : packageDeclarations modules hs = .ok (s,headers)) (member : d ∈ s.program.procs) :
    WorkerName true d.name := by
  obtain ⟨_,_,more⟩ := bind_ok ran
  obtain ⟨_,ok,more⟩ := bind_ok more
  obtain ⟨_,_,done⟩ := bind_ok more
  cases done
  exact CoreSyntax.Linked.names ok member

theorem before (origins) (src : Program)
    (own : Public (admissionProgram src origins).procs d) : Public src.procs d := by
  unfold admissionProgram at own
  split at own
  · exact own
  obtain ⟨_,mem,priv,coord⟩ := own
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp mem
  exact ⟨v,m,priv,coord⟩

private theorem spelled (spell : ∀ d ∈ xs, WorkerName true d.name) (own : Public xs d) : WorkerName true d.name := by
  obtain ⟨src,mem,_,pos⟩ := own
  rw [(Prod.mk.inj pos).1]
  exact spell src mem

theorem prepared (source : packageDeclarations modules hs = .ok (src,headers))
    (bound_ : bindBodies (preparedSource src.program dep symbols origins) false env (some memo) = .ok b)
    (hit : d ∈ b.locals) :
    Assigned src.program.procs d ∧ Valid d := by
  have checked := (Admission.bound_records bound_).2.2
  have form := Check.decl_header (Check.local_decl (Check.declaration_local checked hit)).1
  rcases local_names bound_ hit with private_ | ⟨public_,named⟩
  · exact ⟨.inl private_,.inl private_,form⟩
  obtain ⟨_,mem,priv,pos⟩ := before origins (bindData (bindDisposers src.program dep.records) symbols) named
  obtain ⟨decl,here,_,rfl⟩ := Publication.data_source mem
  rw [Publication.bound_procs] at here
  have own : Public src.program.procs d := ⟨decl,here,priv,pos⟩
  exact ⟨.inr ⟨public_,own⟩,.inr (spelled (fun _ m => parsed source m) own),form⟩

private theorem retained (run : Cost.Cache.rows c locals memo = .ok rows) (mem : r ∈ rows) :
    r.member.signature ∈ locals := by
  obtain ⟨⟨d,body⟩,source,done⟩ := mapM_produced run mem
  change c.cached memo d body = .ok r at done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  cases done
  exact (List.of_mem_zip source).1

private theorem tagged (source : Assigned srcs d) (spell : ∀ t ∈ srcs, WorkerName true t.name) :
    Exposed srcs hidden (mark (hidden.contains d.name) (header d)) := by
  rcases source with priv | ⟨pub,own⟩
  · left; unfold Private mark
    split
    · exact ⟨rfl,priv.2⟩
    · exact priv
  right
  have lex := spelled spell own
  unfold mark
  split
  · rename_i yes; exact ⟨yes.symm,lex,own⟩
  rename_i no;exact ⟨pub.trans (Bool.eq_false_iff.mpr no).symm,lex,own⟩

private theorem advertised (h : Typing.Signature.Header d) : Typing.Signature.Header (mark hidden (header d)) := by
  unfold mark
  split <;> refine ⟨h.params,h.keys,h.bound,h.yes,h.no,?_⟩
  all_goals
    simp only [header,Admission.header,List.map_map]
    exact h.exits

/-- The effective name and visibility of every advertised member.
    The signature is checked for all memo inputs. -/
theorem published (ran : admit id_ modules deps old origins hidden symbols = .ok product) :
    ∃ dep src hs, coalesce deps = .ok dep ∧ packageDeclarations modules dep.headers = .ok (src,hs) ∧
      ∀ m ∈ product.image.members, Exposed src.program.procs hidden m.signature ∧ Valid m.signature := by
  obtain ⟨dep,src,hs,env,s,graph,merged,read,_,_,ok,names⟩ := Publication.admitted ran
  obtain ⟨b,bound_,rows⟩ := Cost.Cache.prepared_rows ok
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at read
  refine ⟨dep,src,hs,merged,read,?_⟩
  intro member mem
  obtain ⟨row,got,from_⟩ := names.fromSource _ mem
  obtain ⟨origin,_,shape⟩ := prepared read bound_ (retained rows got)
  rw [from_.signature]
  have identified := tagged (hidden := hidden) origin (fun _ m => parsed read m)
  refine ⟨identified,?_,advertised shape⟩
  exact identified.imp_right fun h => h.2.1
theorem Valid.internal_iff (ok : Valid d) : '@' ∈ d.name.toList ↔ ¬ WorkerName true d.name := by
  rcases ok.1 with priv | public_
  · exact ⟨fun _ h => h.noIssuer priv.2,fun _ => priv.2⟩
  · exact ⟨fun tag _ => public_.noIssuer tag,fun h => (h public_).elim⟩

/-- A plain worker has neither a link marker nor a column or issuer suffix. -/
theorem Valid.lexical_iff (ok : Valid d) :
    CoreSyntax.Header.Name d.name ↔ '@' ∉ d.name.toList ∧ '.' ∉ d.name.toList ∧ Vive.SourceSlots.marked d.name = false := by
  constructor
  · intro name
    refine ⟨(show CoreSyntax.Header.Symbol d.name from .inl name).noIssuer,?_,name.unlinked⟩
    exact name.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
  · rintro ⟨no,dot,plain⟩
    rcases ok.1 with priv | key | ⟨_,owner,field,key⟩
    · exact (no priv.2).elim
    · exact key.lexical_iff.mpr plain
    · simp [key.1] at dot

theorem Valid.named (ok : Valid d) : d.name ≠ "" := by
  cases ok.1 with
  | inl priv => intro eq; simp [Private,eq] at priv
  | inr valid =>
    rcases valid with name | ⟨_,owner,field,key⟩
    · exact name.nonempty
    · intro eq
      have dot : '.' ∈ d.name.toList := by simp [key.1]
      simp [eq] at dot

theorem Exposed.public_iff (h : Exposed srcs hidden d) :
    d.isPrivate = false ↔ WorkerName true d.name ∧ hidden.contains d.name = false := by
  rcases h with priv | ⟨flag,lex,_⟩
  · have no : ¬ WorkerName true d.name := fun valid => valid.noIssuer priv.2
    simp [no,priv.1]
  · simp [flag,lex]

theorem Exposed.public (h : Exposed srcs hidden d) (visible : d.isPrivate = false) : Public srcs d := by
  rcases h with private_ | ⟨_,_,origin⟩
  · rw [private_.1] at visible; contradiction
  · exact origin

end ViveProofs.Packages.Publication.Naming
