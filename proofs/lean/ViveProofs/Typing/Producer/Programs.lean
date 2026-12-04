-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Authority

/-! From ordinary compilation to the declarative program judgment.
    The fragment inspects declarations, operand placement and the
    structural permissions required at each instruction, including its
    unwind set. The source checker supplies exact frames and masks. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing

def Fragment (p : Checked) (plan : CallFrame.Plan := CallFrame.infer p) :=
  Static p plan ∧ ∀ q ∈ p.procs, body q → InspectedBody p q plan

instance : Decidable (Fragment p plan) := by unfold Fragment; infer_instance

theorem fragment_iff : Fragment p ↔ Static p (CallFrame.infer p) ∧ ∀ q ∈ p.procs, body q → Storage p q :=
  ⟨fun f => ⟨f.1,fun q m impl => (f.2 q m impl).storage⟩,fun f => ⟨f.1,fun q m impl => (f.2 q m impl).inspected⟩⟩

instance (priority := high) : Decidable (Fragment p) := decidable_of_iff _ fragment_iff.symm

theorem Fragment.inspectable (f : Fragment p plan) (nominal : ViveProofs.Typing.Nominals p.records)
    (mem : q ∈ p.procs) (impl : body q) : Inspectable p q plan :=
  ⟨f.2 q mem impl,.inr (.inr ⟨(f.1.2.2.2 q mem).1,nominal.fields⟩),f.1.positionPermissions mem⟩

theorem Fragment.bodies (f : Fragment p plan) (nominal : ViveProofs.Typing.Nominals p.records) (pub : Published p) : Bodies p plan :=
  fun _ mem impl => pub.recognized mem impl (f.inspectable nominal mem impl)

theorem Fragment.implicit (f : Fragment p) (pub : Published p) (source : Capabilities.Source p) (nominal : ViveProofs.Typing.Nominals p.records)
    (unique : (p.procs.map (·.decl.name)).Nodup) (mem : q ∈ p.procs) (impl : body q) :
    ∃ n, Implicit p q.decl.name (CallFrame.infer p) n :=
  Static.implicit f.1 source (f.bodies nominal pub) (CallFrame.inferred_valid p) nominal unique ⟨q,findDecl?_named unique mem,impl⟩

theorem check_implicit (src : Vive.Core.check input = .ok p)
    (fragment : Fragment p) (mem : q ∈ p.procs) (impl : body q) : ∃ n, Implicit p q.decl.name (CallFrame.infer p) n :=
  fragment.implicit (check_published src) (.admitted src) (admitted_nominal src)
    (check_unique src) mem impl

theorem recheck_implicit {image : KeyLower.ConcreteImage} (src : image.recheck = .ok p)
    (fragment : Fragment p) (mem : q ∈ p.procs)
    (impl : body q) : ∃ n, Implicit p q.decl.name (CallFrame.infer p) n :=
  fragment.implicit (recheck_published src) (.rechecked src) (rechecked_nominal src)
    (image.recheck_unique src) mem impl

theorem modules_implicit (src : Vive.Compiler.check modules cfg = .ok p) (fragment : Fragment p)
    (mem : q ∈ p.procs) (impl : body q) : ∃ n, Implicit p q.decl.name (CallFrame.infer p) n := by
  obtain ⟨_,_,src⟩ := Result.bind_ok src
  obtain ⟨_,_,checked⟩ := Result.bind_ok src
  exact check_implicit checked fragment mem impl

theorem files_implicit (src : Vive.Compiler.fromFiles files cfg = .ok p) (fragment : Fragment p)
    (mem : q ∈ p.procs) (impl : body q) : ∃ n, Implicit p q.decl.name (CallFrame.infer p) n := by
  obtain ⟨_,_,checked⟩ := Result.bind_ok src
  exact modules_implicit checked fragment mem impl

theorem source_implicit (src : Vive.Compiler.fromSource text = .ok p) (fragment : Fragment p)
    (mem : q ∈ p.procs) (impl : body q) : ∃ n, Implicit p q.decl.name (CallFrame.infer p) n := by
  obtain ⟨_,_,checked⟩ := Result.bind_ok src
  exact modules_implicit checked fragment mem impl

/-- An admitted file in the fragment has a declarative typing derivation
    for every ordinary entry, including private workers. -/
theorem files_wellTyped (src : Vive.Compiler.fromFiles files cfg = .ok p) (fragment : Fragment p)
    (mem : q ∈ p.procs) (impl : body q) : ∃ n, WellTyped p q.decl.name n := by
  obtain ⟨n,checked⟩ := files_implicit src fragment mem impl
  exact ⟨n,checked.typed⟩

/-- The independent verifier succeeds on the masks and instructions
    emitted by ordinary admission of these files. -/
theorem files_certified (src : Vive.Compiler.fromFiles files cfg = .ok p) (fragment : Fragment p)
    (mem : q ∈ p.procs) (impl : body q) : (certify p q.decl.name).isOk :=
  certify_iff.mpr (files_implicit src fragment mem impl)

theorem source_certified (src : Vive.Compiler.fromSource text = .ok p) (fragment : Fragment p)
    (mem : q ∈ p.procs) (impl : body q) : (certify p q.decl.name).isOk :=
  certify_iff.mpr (source_implicit src fragment mem impl)

end ViveProofs.Typing.Producer
