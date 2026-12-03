-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Sources
import Vive.Core.Instantiation

/-! Recover the growth constraints contributed by each candidate call
    before searching concrete procedure instances. -/
namespace Vive.Core.TypeGrowth

abbrev Call := String × List Ty

def BoundCall (p : Checked) (caller : CheckedProc) (site : Call) (es : List Edge) :=
  ∃ dst, p.findProc? site.1 = some dst ∧ Supplies es caller.decl.name site.1 dst.decl.params site.2

private theorem survives (ok : BoundCall p q c es) (le : es ⊆ more) : BoundCall p q c more := by
  obtain ⟨dst,found,sent⟩ := ok
  exact ⟨dst,found,fun _ m => le (sent m)⟩

private theorem gathered {f : α → List Edge → Result (ForInStep (List Edge))} {P : α → List Edge → Prop}
    {items : List α} (lift_ : ∀ x s t, P x s → s ⊆ t → P x t) (ran : forIn items seed f = .ok out)
    (step : ∀ x s b, f x s = .ok b → ∃ t, b = .yield t ∧ s ⊆ t ∧ P x t) :
    seed ⊆ out ∧ ∀ x ∈ items, P x out := by
  induction items generalizing seed with
  | nil => cases Except.ok.inj ran; simp
  | cons x xs ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨b,first,ran⟩ := Result.bind_ok ran
    obtain ⟨t,rfl,sub,here⟩ := step x seed b first
    obtain ⟨next,rest⟩ := ih ran
    exact ⟨fun _ m => next (sub m),List.forall_mem_cons.mpr ⟨lift_ _ _ _ here next,rest⟩⟩

theorem raw (get : Checked.procedure p n = .ok q) : p.findProc? n = some q := by
  unfold Checked.procedure at get
  cases h : p.findProc? n <;> rw [h] at get
  · contradiction
  · cases Except.ok.inj get; rfl

def nativeGraph (p : Checked) := p.nativeEdges.toOption.getD []

theorem extracted (ok : finiteNativeInstantiations p = .ok ()) :
    p.nativeEdges = .ok (nativeGraph p) ∧ check (nativeGraph p) = .ok () := by
  obtain ⟨edges,read_,ran⟩ := Result.bind_ok ok
  simpa [nativeGraph,read_,Except.toOption] using ran

def routes (p : Checked) := p.methods.filter fun (_,row) => !row.receivers.isEmpty || !row.families.isEmpty

def family (source : Ty) (entry : String × InterfaceImpl) : Call :=
  let (name,impl) := entry
  let args := match source with
    | .named n xs => if n == name then xs else []
    | .var _ => List.replicate impl.params.length source
    | _ => []
  (impl.target,args)

def receiver (source : Ty) (tail : List Ty) (entry : Ty × String) : Option Call :=
  (source.receiverBindings? entry.1).map fun fixed => (entry.2,tail.map (·.subst fixed))

def alternatives (p : Checked) (c : Call) :=
  match (routes p).lookup c.1, c.2.head? with
  | some row, some source =>
    if (row.targets.lookup c.2).isSome then [] else
      row.families.map (family source) ++ row.receivers.filterMap (receiver source c.2.tail)
  | _,_ => []

def recipes (p : Checked) (c : Call) := c :: alternatives p c

def Covered (p : Checked) (q : CheckedProc) (raw : Call) (es : List Edge) :=
  ∀ c ∈ recipes p raw, BoundCall p q c es

def Collected (p : Checked) (q : CheckedProc) (es : List Edge) :=
  ∃ sites, q.callSites = .ok sites ∧ ∀ c ∈ sites, Covered p q c es

def Complete (p : Checked) (es : List Edge) := ∀ q ∈ p.procs, Collected p q es

private theorem preserved (all : Covered p q c es) (le : es ⊆ more) : Covered p q c more :=
  fun t m => survives (all t m) le

private theorem extended (all : Collected p q es) (le : es ⊆ more) : Collected p q more := by
  obtain ⟨cs,read_,sites⟩ := all
  exact ⟨cs,read_,fun t m => preserved (sites t m) le⟩

/-- Every recipe emitted by the collector has a checked callee and
    contributes all of its parameter arcs to the checked graph. -/
theorem collected {p : Checked} (ok : p.nativeEdges = .ok es) : Complete p es := by
  simp only [Checked.nativeEdges,pure_bind,bind_pure] at ok
  refine (gathered (P := Collected p) (fun _ _ _ => extended) ok ?_).2
  intro q prior b h
  obtain ⟨sites,source,h⟩ := Result.bind_ok h
  obtain ⟨t,all,h⟩ := Result.bind_ok h
  cases Except.ok.inj h
  have hit : prior ⊆ t ∧ ∀ x ∈ sites, Covered p q x t := by
    refine gathered (P := Covered p q) (fun _ _ _ => preserved) all ?_
    intro ⟨n,args⟩ before b done
    obtain ⟨dst,found,done⟩ := Result.bind_ok done
    let base := add before q.decl.name n dst.decl.params args
    have raw_ : BoundCall p q (n,args) base := ⟨dst,raw found,supplies ..⟩
    have keeps : before ⊆ base := retains ..
    have simple (nil : alternatives p (n,args) = []) (here : b = .yield base) :
        ∃ after, b = .yield after ∧ before ⊆ after ∧ Covered p q (n,args) after := by
      exact ⟨base,here,keeps,by simpa [Covered,recipes,nil] using raw_⟩
    cases lookup : (routes p).lookup n with
    | none =>
      refine simple (by simp [alternatives,lookup]) ?_
      unfold routes at lookup
      simp only [lookup] at done
      exact (Except.ok.inj done).symm
    | some row =>
      have same := lookup
      unfold routes at lookup
      simp only [lookup] at done
      cases head : args.head? with
      | none =>
        refine simple (by simp [alternatives,same,head]) ?_
        simp only [head] at done
        exact (Except.ok.inj done).symm
      | some src =>
        simp only [head] at done
        by_cases exact_ : (row.targets.lookup args).isSome
        · simp only [exact_,if_true] at done
          exact simple (by simp [alternatives,same,head,exact_]) (Except.ok.inj done).symm
        simp only [exact_,if_false] at done
        obtain ⟨a,families,done⟩ := Result.bind_ok done
        obtain ⟨z,receivers,done⟩ := Result.bind_ok done
        have first : base ⊆ a ∧ ∀ pair ∈ row.families, BoundCall p q (family src pair) a := by
          refine gathered (fun _ _ _ => survives) families ?_
          intro ⟨name,impl⟩ s b step
          obtain ⟨d,get,sent⟩ := Result.bind_ok step
          cases Except.ok.inj sent
          exact ⟨_,rfl,retains ..,d,raw get,supplies ..⟩
        have last : a ⊆ z ∧ ∀ pair ∈ row.receivers, ∀ c, receiver src args.tail pair = some c → BoundCall p q c z := by
          refine gathered (P := fun pair es => ∀ c, receiver src args.tail pair = some c → BoundCall p q c es) (fun _ _ _ prev le c sel => survives (prev c sel) le) receivers ?_
          intro ⟨policy,impl⟩ s b step
          cases binding : src.receiverBindings? policy <;> simp only [binding] at step
          · cases Except.ok.inj step
            exact ⟨_,rfl,fun _ m => m,by simp [receiver,binding]⟩
          obtain ⟨d,get,sent⟩ := Result.bind_ok step
          cases Except.ok.inj sent
          refine ⟨_,rfl,retains ..,fun c eq => ?_⟩
          simp only [receiver,binding,Option.map_some] at eq
          cases Option.some.inj eq
          exact ⟨d,raw get,supplies ..⟩
        have sub : base ⊆ z := fun _ m => last.1 (first.1 m)
        refine ⟨_,(Except.ok.inj done).symm,fun _ m => sub (keeps m),fun c mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | alt
        · exact survives raw_ sub
        simp only [alternatives,same,head,exact_,if_false] at alt
        rcases List.mem_append.mp alt with fam | recv
        · obtain ⟨k,m,rfl⟩ := List.mem_map.mp fam
          exact survives (first.2 k m) last.1
        obtain ⟨k,m,r⟩ := List.mem_filterMap.mp recv
        exact last.2 k m _ r
  exact ⟨t,rfl,hit.1,sites,source,hit.2⟩

def sites (p : Checked) := p.procs.flatMap fun q => q.callSites.toOption.getD []
def templates (p : Checked) := (sites p).flatMap Prod.snd

theorem listed (at_ : q ∈ p.procs) (calls : CheckedProc.callSites q = .ok found) (m : c ∈ found) :
    c ∈ sites p :=
  List.mem_flatMap.mpr ⟨q,at_,by simpa [calls,Except.toOption] using m⟩

theorem owner {p : Checked} (hit : p.findProc? name = some q) : q ∈ p.procs ∧ q.decl.name = name := by
  rw [Checked.findProc?_eq] at hit
  exact ⟨List.mem_of_find?_eq_some hit,by simpa using List.find?_some hit⟩

theorem children {p : Checked} (plain : p.methods = []) (read_ : p.findProc? x.name = some q)
    (seen : CheckedProc.callSites q = .ok cs) :
    p.methodCallees x = .ok (ProcInstance.atSites cs (q.decl.params.zip x.types)) := by
  simp only [Checked.methodCallees,read_,CheckedProc.calleesAt,seen,Checked.selectCallees,plain,bind,Except.bind]; rfl

end Vive.Core.TypeGrowth
