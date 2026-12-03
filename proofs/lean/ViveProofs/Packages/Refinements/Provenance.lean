-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Refinements.Movement

namespace ViveProofs.Packages.Refinements
open Vive.Core Vive.Compiler.Package

open Refinement (Contracts declared sourceRange)
open SSA (Site Exit)
open Reference Optimization.WordFacts.Physical

/-- Check the interval or wrapped interval, independent of which
procedure declared it or which label carries the value. -/
def includes (r : WordContract) (source : Option WordContract) := source.any fun src =>
  (!src.wraps && r.contains src.low src.high) || (src.wraps && r.wraps && src.high ≤ r.high && r.low ≤ src.low)

private theorem covers (h : includes r initial) (got : ∀ a, initial = some a → Fits a w) : Fits r w := by
  unfold includes at h
  cases initial with
  | none => contradiction
  | some a =>
    rcases Bool.or_eq_true_iff.mp h with usual|wrapped
    · exact Fits.of_source (got a rfl) usual
    · exact Fits.of_wrapped (got a rfl) wrapped

def supplied (rules : Contracts) (site : Site) (exit : Exit) (slot : Nat) (r : WordContract) : Bool :=
  match site.lower with
  | .step (.call name _ args _) .. =>
    exit != .preflight && args.zipIdx.any fun (home,i) =>
      home == slot && !((args.drop (i+1)).contains slot) && includes r (declared rules name (direction (exit == .success)) i)
  | _ => false

theorem offered (from_ : Issued rules site exit s) (h : supplied rules site exit i r) (got : Has s i x) : Fits r x := by
  unfold supplied at h
  split at h <;> try contradiction
  rename_i name ts args ws y n ins
  obtain ⟨ok,pick⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨⟨slot,j⟩,at_,yes⟩ := List.any_eq_true.mp pick
  simp only [Bool.and_eq_true,beq_iff_eq] at yes
  obtain ⟨⟨rfl,last⟩,have_⟩ := yes
  apply covers have_
  intro src src_
  exact from_ _ _ _ _ _ _ ins (by simpa using ok) _ _ _ _ (List.mem_zipIdx_iff_getElem?.mp at_)
    (by simpa using last) src_ got

structure Obligation where
  pc : Nat
  home : Nat
  low : Nat
  high : Nat
  wraps : Bool
  deriving DecidableEq, Hashable, Repr

instance : BEq Obligation := instBEqOfDecidableEq

abbrev Obligation.rule (d : Obligation) : WordContract := ⟨"",d.home,d.low,d.high,d.wraps,[]⟩
abbrev request (pc i : Nat) (r : WordContract) : Obligation := ⟨pc,i,r.low,r.high,r.wraps⟩

def requirements (q : CheckedProc) (rules : Contracts) (pc : Nat) : List Obligation :=
  (homes q.graph pc).filterMap fun i => (sourceRange q rules pc i).map (request pc i)

theorem required (src : sourceRange q rules pc i = some r) : request pc i r ∈ requirements q rules pc := by
  obtain ⟨v,at_,_⟩ := Option.bind_eq_some.mp src
  exact List.mem_filterMap.mpr ⟨i,home at_,by simp [src]⟩

def Obligation.holds (d : Obligation) (s : Slots) := ∀ w, Has s d.home w → Fits d.rule w

def NeedAt (pc : Nat) (s : Slots) (ds : List Obligation) := ∀ d ∈ ds, d.pc = pc → d.holds s

def Starts (q : CheckedProc) (rules : Contracts) (d : Obligation) :=
  ∀ s, Domain rules q.decl.name "entry" s → d.holds s

def fromEntry (q : CheckedProc) (rules : Contracts) (d : Obligation) : Option (PLift (Starts q rules d)) :=
  if pass : includes d.rule (declared rules q.decl.name "entry" d.home) then
    some ⟨fun _ entered _ word => covers pass (fun _ decl => entered.source decl word)⟩
  else none

def Supports (rules : Contracts) (plan : CallFrame.Plan) (pc : Nat) (site : Site) (edge : Exit) (d : Obligation)
    (needs : List Obligation) :=
  ∀ s t, NeedAt pc s needs → Transfer plan site edge s t → Issued rules site edge t → d.holds t

theorem Supports.weaken (h : Supports rules plan pc site exit d needs) (sub : ∀ n ∈ needs, n ∈ all) :
    Supports rules plan pc site exit d all :=
  fun s t have_ => h s t (fun n mem => have_ n (sub n mem))

/-- A range acquired on a call exit comes from the last restoration to
its home. Trace scalar copies through predecessors even when the sparse
SSA map omits the temporary on an intervening instruction. -/
def prior (rules : Contracts) (plan : CallFrame.Plan) (pc : Nat) (site : Site) (exit : Exit) (d : Obligation) :
    Option {needs // Supports rules plan pc site exit d needs} := do
  if h : supplied rules site exit d.home d.rule then return ⟨[],fun _ _ _ _ take _ got => offered take h got⟩
  match h : source plan site exit d.home with
  | none => none
  | some (.reg home) =>
    return ⟨[{d with home, pc}],fun _ _ need carry _ x has => need _ (.head _) rfl x (carry.source h has)⟩
  | some (.lit n) =>
    if fit : d.rule.contains n.toNat n.toNat then
      return ⟨[],fun _ _ _ carry _ _ has => by
        have eq := carry.source h has
        cases eq
        exact fit⟩
    none

end ViveProofs.Packages.Refinements
