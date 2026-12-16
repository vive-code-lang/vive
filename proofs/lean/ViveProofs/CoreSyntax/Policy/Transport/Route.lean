-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Transport.Resolution
import ViveProofs.CoreSyntax.Policy.Transport.Arguments.Index
import ViveProofs.CoreSyntax.Policy.Transport.Patterns
import ViveProofs.CoreSyntax.Policy.Transport.Dispatch
import ViveProofs.CoreSyntax.Policy.Transport.Publication

/-! Trace a direct call from a named input body through both
    control expansions, argument preparation and final allocation.
    Its type selection and actual indices are the ones issued. -/
namespace ViveProofs.CoreSyntax.Policy.Transport
open Vive.Core
open Diagnostics.Sites (Path)

theorem Groups.moved (h : Groups xs ys) {pc : Nat} (site : xs[pc]? = some ln) (plain : Direct ln) :
    ∃ pre tail, Groups (xs.take pc) pre ∧ ys = pre ++ ln :: tail := by
  induction h generalizing pc with
  | nil => simp at site
  | next span _ ih =>
    cases pc with
    | zero =>
      cases Option.some.inj site
      cases span with
      | kept => exact ⟨[],_,.nil,rfl⟩
      | matched spec _ _ => have e := plain.head; simp [spec] at e
    | succ i =>
      obtain ⟨pre,tail,found,eq⟩ := ih (pc:=i) site
      exact ⟨_,tail,.next span found,by rw [eq,List.append_assoc]⟩

variable {o : Admission.Origin}

def Moved (s : Path o) (pc idx : Nat) (ln : Line) :=
  ∃ pre tail, Groups (s.dispatched.body.toList.take pc) pre ∧
    s.matched.body.toList = pre ++ ln :: tail ∧ idx = pre.length

theorem Moved.present {s : Path o} (h : Moved s pc idx ln) : s.matched.body[idx]? = some ln := by
  obtain ⟨pre,tail,_,eq,rfl⟩ := h
  rw [←Array.getElem?_toList,eq]
  simp

theorem before (s : Path o) {pc : Nat} (at_ : s.input.body[pc]? = some ln) (plain : Direct ln) :
    s.dispatched.body[pc]? = some ln ∧ ∃ k, Moved s pc k ln := by
  have keep := CoreSyntax.Dispatch.kept s.dispatch at_ (by
    rintro ⟨_,_,_,shape,rfl|rfl⟩ <;> have tag := plain.head <;> simp [shape] at tag)
  obtain ⟨pre,tail,g,eq⟩ := (matched s.match_).moved (pc:=pc) (by simpa using keep) plain
  exact ⟨keep,_,pre,tail,g,eq,rfl⟩

structure Route (s : Path o) (q : CheckedProc) (idx : Nat) (src : Line) where
  sent : s.dispatched.body[idx]? = some src
  matchedPC : Nat
  moved : Moved s idx matchedPC src
  invocation : Vive.Source.Invocation
  read : src.content.call? = .ok (some invocation)
  choice : Choice o.source o.scope o.raw.methods s.matched src invocation
  preparedPC : Nat
  offset : Offset o.source o.scope o.raw.methods s.matched s.results matchedPC preparedPC
  edge : Check.Continuation
  plan : Prepared s.prepared preparedPC (annotated choice.decl src) choice.op edge
  pc : Nat
  resolved : Line
  same : metadata resolved = metadata (annotated choice.decl src)
  site : Passage s preparedPC pc resolved choice.op
  reads : ReadMap
  typed : reads.Typed q.decl.slots.toArray
  output : StepAt q.decl q.code pc (ordered s choice.op resolved) (.call choice.target.name choice.types (choice.actuals.map Prod.fst)
    ((choice.actuals.filterMap Prod.snd).map reads.window))

def Route.row (r : Route s q i src) : Line := ordered s r.choice.op r.resolved

theorem Route.authority (r : Route s q i src) :
    r.row.requiresSpawn = (src.requiresSpawn || r.choice.decl.spawn? == some true) :=
  congrArg Line.requiresSpawn r.same

theorem Route.issuer (r : Route s q i src) : r.row.issuedIn = src.issuedIn := by
  have eq := congrArg Line.issuedIn r.same
  exact eq

def Route.windows (r : Route s q idx src) : List CallWindow :=
  (r.choice.actuals.filterMap Prod.snd).map r.reads.window

/-- SSA rewrites the start and count with the worker's typed read map.
    The original projection is bound at the same source position. -/
theorem Route.window (r : Route s q idx src) (mem : w ∈ r.windows) :
    ∃ original, r.choice.SourceWindow original ∧ w = r.reads.window original := by
  obtain ⟨original,here,rfl⟩ := List.mem_map.mp mem
  exact ⟨original,r.choice.window here,rfl⟩

theorem route (s : Path o) (f : o.Frame q s.candidate) {pc : Nat}
    (hit : s.input.body[pc]? = some ln) (direct : Direct ln) : Nonempty (Route s q pc ln) := by
  obtain ⟨at_,k,move⟩ := before s hit direct
  obtain ⟨j,edge,offset,inv,read,c,plan⟩ := prepared s.prepare move.present direct
  obtain ⟨i,ln,reads,same,from_,typed,output⟩ := plan.allocated f
  exact ⟨⟨at_,k,move,inv,read,c,j,offset,edge,plan,i,ln,same,from_,reads,typed,output⟩⟩

end ViveProofs.CoreSyntax.Policy.Transport
