-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Accounting
import ViveProofs.Typing.Producer.IssuedProjection
import ViveProofs.Execution.Specialization.Selection

/-! Collect the facts supplied by the production file compiler and
    root selector. The source fragment gives a declarative typing
    derivation. Specialization supplies concrete calls and the
    declaration constraints required for physical preservation. -/
namespace ViveProofs.Execution
open Vive.Core Reference
open FrameOccupancy.Composition (Inputs)

structure Produced (g : Checked) (root : String) (n : Typing.Notes) : Prop where
  typed : Typing.WellTyped g root n
  concrete : Typed.Monomorphic g
  keys : Typed.NoKeys g
  methods : Typed.MethodArity g
  records : RecordForms g.records
  literals : ByteLiterals.Interned g

theorem Produced.instantiated (h : Produced g root n) : Typed.Instantiated g root n := h.concrete.instantiated h.typed

theorem Produced.dispatch (h : Produced g root n) : Typed.Dispatch g root n := h.methods.dispatch h.typed h.instantiated

theorem Produced.image (h : Produced g root n) : Image g root :=
  ⟨.direct h.concrete h.keys,h.methods,h.records,h.literals⟩

theorem Produced.checked (lib : Specialization.Library)
    (checked : check raw = .ok p) (forms : RecordForms p.records)
    (sel : p.prepareRoots root = .ok (g,names)) (fragment : ViveProofs.Typing.Producer.Fragment g)
    (found : g.findProc? root = some q) (impl : Typing.body q) : ∃ n, Produced g root n := by
  rw [Surface.RootSelection.cached_eq] at sel
  have many := (Surface.RootSelection.singleton_iff p root).mpr sel
  obtain ⟨member,same⟩ := findDecl?_member found
  obtain ⟨n,typed⟩ := ViveProofs.Typing.Producer.core_specialized checked many (fragment.selected lib.headers many) member impl
  rw [same] at typed
  exact ⟨n,typed.typed,ViveProofs.Typing.Producer.Images.specialized_monomorphic lib.headers many,
    Specialization.specialized lib (.of_check checked) many,
    (Typed.MethodArity.checked checked).selected sel,forms.perm (Checked.reachableNamed_records sel),
    Checked.reachableNamed_interned (check_interned checked) sel⟩

/-- The source compiler establishes the declarative typing and
    concrete code premises for every retained local root. -/
theorem Produced.files {files : Vive.Source.Files} (lib : Specialization.Library)
    (src : Vive.Compiler.fromFiles files = .ok p) (sel : p.prepareRoots root = .ok (g,names))
    (found : g.findProc? root = some q) (impl : Typing.body q) : ∃ n, Produced g root n := by
  have forms := Vive.Compiler.file_forms src
  have inputs := ViveProofs.Typing.Producer.IssuedProjection.inputs src
  obtain ⟨_,_,src⟩ := Result.bind_ok src
  obtain ⟨_,decl,checked⟩ := Result.bind_ok src
  rw [Surface.RootSelection.cached_eq] at sel
  have many := (Surface.RootSelection.singleton_iff p root).mpr sel
  have callback := ViveProofs.Typing.Producer.Protocol.Callback.modules decl
  obtain ⟨n,typed⟩ := (ViveProofs.Typing.Producer.IssuedProjection.specialized lib.headers checked callback many inputs found impl).1
  exact ⟨n,typed,ViveProofs.Typing.Producer.Images.specialized_monomorphic lib.headers many,
    Specialization.specialized lib (.of_check checked) many,
    (Typed.MethodArity.checked checked).selected sel,forms.perm (Checked.reachableNamed_records sel),
    Checked.reachableNamed_interned (check_interned checked) sel⟩

theorem forced_code (library : Specialization.Library) (source : Specialization.Source p)
    (lower : lowerKeys p root = .ok g) : Typed.Lowered g := by
  obtain ⟨_,_,_,_,made,again,cut⟩ := KeyLower.lowerKeys_build lower
  refine ⟨?_,.specialized lower,Specialization.lowered library source lower⟩
  intro q mem
  obtain ⟨_,member,shape⟩ := cut.worker mem
  exact shape.signature.1.trans (KeyLower.ConcreteImage.recheck_parameters _
    (ViveProofs.Typing.Producer.Images.built_headers made (.inr library.headers)) again member)

theorem localBody (h : Typed.Lowered g) (found : g.findProc? root = some q)
    (leaf : q.decl.nativeLeaf = none) : Typing.body q := by
  have mem := (findDecl?_member found).1
  have params := h.mono _ mem
  have bad := h.methods _ mem leaf
  cases method : q.decl.isMethod <;> simp_all [Typing.body]

/-- The interpreter's forced specialization has the same source
    guarantees as the batch selector. -/
theorem Produced.forced (lib : Specialization.Library) (source : Specialization.Source p) (forms : RecordForms p.records)
    (lower : lowerKeys p root = .ok g) (fragment : ViveProofs.Typing.Producer.Fragment g)
    (found : g.findProc? root = some q) (leaf : q.decl.nativeLeaf = none) : ∃ n, Produced g root n := by
  have code := forced_code lib source lower
  obtain ⟨mem,same⟩ := findDecl?_member found
  have local_ := localBody code found leaf
  obtain ⟨n,typed⟩ := ViveProofs.Typing.Producer.lowered_implicit lower
    ⟨Packages.Preparation.lowered_names lib.headers lower,fragment⟩ mem local_
  rw [same] at typed
  exact ⟨n,typed.typed,code.mono,code.keys,code.methods,forms.perm (lowerKeys_records lower),lowerKeys_interned lower⟩

theorem Produced.forced_files {files : Vive.Source.Files} (lib : Specialization.Library)
    (src : Vive.Compiler.fromFiles files = .ok p) (lower : lowerKeys p root = .ok g)
    (found : g.findProc? root = some q) (leaf : q.decl.nativeLeaf = none) : ∃ n, Produced g root n := by
  have forms := Vive.Compiler.file_forms src
  have origin : Specialization.Source p := by
    obtain ⟨_,_,src⟩ := Result.bind_ok src
    obtain ⟨_,_,checked⟩ := Result.bind_ok src
    exact .of_check checked
  have code := forced_code lib origin lower
  obtain ⟨n,typed⟩ := (ViveProofs.Typing.Producer.IssuedProjection.forced src lower found (localBody code found leaf)).1
  exact ⟨n,typed,code.mono,code.keys,code.methods,forms.perm (lowerKeys_records lower),lowerKeys_interned lower⟩

theorem Produced.accounting (h : Produced g root n) (tags : Typed.WordTags g.records)
    (ordinary : Typed.Accounting.NoPools g root n) : Typed.Accounting.Program g root n :=
  ⟨h.typed,h.dispatch,h.instantiated,h.records,tags,ordinary⟩

/-- Every frame of an execution prefix realizes its inferred state.
    The valid store accounts for runtime pool and region allocation. -/
theorem Produced.prefix_ (h : Produced g root n) (tags : Typed.WordTags g.records)
    (given : Typed.Supplies g origin oracle) (input : Typed.Stores r g origin initial)
    (found : g.findProc? root = some q) (slots : @Inputs r g.records q.decl args)
    (run : Provider.Prefix g policy oracle q args initial host f saved final state) :
    ∃ t, Typed.Later r t ∧ Typed.Stores t g origin final ∧ ∃ start, @Typed.Active t g root n policy f.proc start f.pc f.slots :=
  Typed.prefix_stores h.typed h.dispatch h.instantiated h.records tags given input found slots run

/-- At every prefix of an ordinary execution, the next instruction
    advances, terminates or requests a typed provider reply. -/
theorem Produced.progress (h : Produced g root n) (tags : Typed.WordTags g.records)
    (ordinary : Typed.Unscheduled g) (given : Typed.Supplies g origin oracle)
    (input : Typed.Stores r g origin initial) (found : g.findProc? root = some q) (slots : @Inputs r g.records q.decl args)
    (run : Provider.Prefix g policy oracle q args initial host f saved final state) :
    ∃ t, Typed.Later r t ∧ Typed.Stores t g origin final ∧ Typing.Reached g root n f.proc f.pc ∧
      @Typed.Progress t g policy f saved final :=
  Typed.progress_stores h.typed h.dispatch h.instantiated h.records tags
    (Typed.Lowered.sequential ⟨h.concrete,h.methods,h.keys⟩ ordinary h.typed)
    given input found slots run

/-- The release, retention and ancestry obligations of a declaration
    can be used with the typed carrier schemas of the selected graph. -/
theorem Produced.origins (h : Produced g root n) (tags : Typed.WordTags g.records)
    (codes : Typed.Loans.Stored.Valid family g root n) (given : Typed.Loans.Supplies g origin oracle family)
    (input : Typed.Stores r g origin initial) (found : g.findProc? root = some q)
    (slots : @Inputs r g.records q.decl args) (loans : Typed.Loans.Stored.Bound family q.decl args args)
    (run : Provider.Execution g policy oracle (Machine.frame q args) [] initial host (.returned ok results) final state) :
    ∃ t, Typed.Later r t ∧ Typed.Stores t g origin final ∧ @Typed.Loans.Outcome t g.records q.decl args ok results family :=
  Typed.Loans.returned_stores h.typed h.dispatch h.instantiated h.records tags codes given input found slots run loans

end ViveProofs.Execution
