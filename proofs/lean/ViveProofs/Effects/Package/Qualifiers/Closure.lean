-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Qualifiers.Module
import ViveProofs.Effects.Package.Headers

/-! A name selecting a module before logical closure selects its
    corresponding module afterwards. This includes archived owners
    whose own aliases were expanded by the producer. -/
namespace ViveProofs.Effects.Package.Qualifiers
open Vive.Surface Vive.Surface.Package
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

theorem decoded (valid : Headers.Decoded m) : Closed s m m := by
  refine ⟨rfl,by simp [Forwardable,valid.2],fun _ _ => ⟨Resolves.member,?_⟩⟩
  intro path
  cases path with
  | member h => exact h
  | alias _ request _ _ _ => simp [valid.2] at request

theorem updated (cap : Manifest.Captured o pkg ordinary specs docs trace i) (known : Known trace.scope m) :
    ∃ u, Known i.scope u ∧ Closed trace.scope m u := by
  by_cases local_ : m ∈ trace.registry.modules
  · obtain ⟨u,_,found,closed⟩ := cap.batch.stored cap.source_scope.2 local_
    exact ⟨u,found,closed⟩
  have separate_ : ∀ a ∈ trace.registry.modules, a.origin ≠ m.origin := by
    intro a mem eq
    have prev := cap.source_scope.2 a mem
    unfold Known at prev
    rw [eq,known] at prev
    exact local_ ((Option.some.inj prev).symm ▸ mem)
  have stored : Known i.scope m := (cap.batch.external separate_).trans known
  rcases cap.known known with ⟨b,mem,rfl⟩ | ⟨_,_,pass⟩
  · exact (local_ (cap.incoming mem)).elim
  · exact ⟨m,stored,decoded (Headers.decoded pass)⟩

theorem maintained (cap : Manifest.Captured o pkg ordinary specs docs trace i) (loc : Locates trace.scope k m) :
    ∃ u, Locates i.scope k u ∧ Closed trace.scope m u := by
  obtain ⟨u,known,closed⟩ := updated cap loc.2
  refine ⟨u,⟨?_,known⟩,closed⟩
  rw [(cap.batch.scope cap.source_scope.1).1,closed.origin,loc.1]

def Refers (s : Scope) (m : Interface) (name : String) (dst : Interface) (n : String) :=
  ∃ q k, qualified name = some (q,n) ∧ m.imports[q]? = some k ∧ Locates s k dst

theorem Refers.known (r : Refers s m name dst n) : Known s dst :=
  let ⟨_,_,_,_,loc⟩ := r
  loc.2

theorem Refers.different (r : Refers s m name dst n) (label : Symbols.Simple x) : x ≠ name := by
  rintro rfl
  obtain ⟨_,_,qual,_⟩ := r
  rw [Inference.Package.Workers.unqualified label] at qual
  contradiction

theorem Refers.later (cap : Manifest.Captured o pkg ordinary specs docs trace i)
    (src : Refers trace.scope m name dst n) (change_ : Closed trace.scope m v) :
    ∃ u, Closed trace.scope dst u ∧ Refers i.scope v name u n := by
  obtain ⟨q,k,spell,first,loc⟩ := src
  obtain ⟨u,next,closed⟩ := maintained cap loc
  exact ⟨u,closed,q,k,spell,by rw [change_.header]; exact first,next⟩

theorem Refers.key {v : Claims.Context} (ref : Refers v.scope v.owner t.text dst n)
    (coh : Coherent v.scope) (present : n ∈ dst.members) (free : t.text ∉ v.privateNames)
    (read : v.resolve t = .ok out) : out.text = memberName dst.package dst.name n := by
  obtain ⟨q,k,spell,first,loc⟩ := ref
  have slot : v.qualifiedModule q t.toSite = .ok dst := by
    rw [imported first]
    exact (module_iff coh).mpr loc
  exact congrArg Token.text (member_key spell slot present free read)

theorem reference (edge : Destination s m d r) :
    ∃ f t, d.value = .function f ∧ f.body = .forwarding t r.bindings ∧ Refers s m t.text r.owner r.callee :=
  let ⟨f,t,q,k,src,call,spell,first,loc,_⟩ := edge
  ⟨f,t,src,call,q,k,spell,first,loc⟩

end ViveProofs.Effects.Package.Qualifiers
