-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Focus

/-! A literal put observes only the table preserved on its own
    incoming paths. A forwarded actual must carry a preservation
    claim for precisely those exits that can reach such a put. -/
namespace ViveProofs.Typing.Producer.Observations
open Vive.Core

def forwards (code : Array Instr) (k : Nat) (known : Supply) (side : Bool) : Op → Bool
  | .call name _ args _ =>
    args.zipIdx.all fun (i,j) => clear code k (· == i) || known (name,j,side)
  | _ => clear code k (fun _ => true)

private theorem more (h : Supply.Includes a b) (w : forwards code k a side op) : forwards code k b side op := by
  unfold forwards at w ⊢
  split at w <;> simp_all only [forwards]
  simp only [List.all_eq_true,Bool.or_eq_true] at w ⊢
  exact fun v mem => (w v mem).imp_right (h _)

private theorem promised {p q : CallFrame.Plan} (l : Supply.Includes a p.contains) (r : Supply.Includes a q.contains) (pos : Sees code i k)
    (same : forwards code k a side (.call name ts args ws)) :
    CallFrame.keeps p i side (.call name ts args ws) = CallFrame.keeps q i side (.call name ts args ws) := by
  have both {j : Nat} (mem : (i,j) ∈ args.zipIdx) : a (name,j,side) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp same (i,j) mem) with clear_ | has
    · have diff := released clear_ pos
      simp at diff
    exact has
  have eq (x j : Nat) (mem : (x,j) ∈ args.zipIdx) :
      (x != i || (p.contains (name,j,side) && !ws.any (·.position == j))) =
      (x != i || (q.contains (name,j,side) && !ws.any (·.position == j))) := by
    by_cases here : x = i
    · subst x
      rw [l _ (both mem),r _ (both mem)]
    simp [bne_iff_ne.mpr here]
  apply Bool.eq_iff_iff.mpr
  simp only [CallFrame.keeps,List.all_eq_true]
  constructor <;> rintro ok ⟨slot,index⟩ pair <;> have has := ok (slot,index) pair
  · simpa only [eq _ _ pair] using has
  simpa only [eq _ _ pair] using has

private theorem congruent {p q : CallFrame.Plan} (first : Supply.Includes a p.contains) (second : Supply.Includes a q.contains)
    (r : ReadMap) (ready : stable (r.operation op) ∨ forwards code k a side (r.operation op)) :
    Keeps code k p q op (r.operation op) side := by
  intro i relevant
  rcases ready with old | new_
  · exact keeps_eq _ _ (by rwa [←stable_eq r op])
  by_cases call : primitive op
  · have rule {o : Op} (prim : primitive o) : forwards code k a side o = clear code k (fun _ => true) := by
      unfold forwards
      split <;> first | contradiction | rfl
    rw [rule ((primitive_eq r op).trans call)] at new_
    exact Bool.noConfusion (released new_ relevant)
  unfold primitive at call
  split at call <;> try contradiction
  rename_i name ts args ws
  rw [Allocation.map_call] at new_ ⊢
  have h := promised (ts:=ts) (args:=args) (ws:=ws) (name:=name) (side:=side) first second relevant new_
  simpa [CallFrame.keeps,Function.comp_def] using h

def transparent (code : Array Instr) (known : Supply) : Instr → Bool
  | .step op y n => stable op || (forwards code y known true op && forwards code n known false op)
  | _ => true

theorem forward (h : Supply.Includes a b) (ok : transparent code a ins) : transparent code b ins := by
  cases ins <;> try rfl
  simp only [transparent,Bool.or_eq_true,Bool.and_eq_true] at ok ⊢
  exact ok.imp_right (fun ⟨x,y⟩ => ⟨more h x,more h y⟩)

theorem transparent_keeps {p q : CallFrame.Plan} (first : Supply.Includes a p.contains) (second : Supply.Includes a q.contains)
    (r : ReadMap) (ok : transparent code a (.step (r.operation op) y n)) :
    Keeps code y p q op (r.operation op) true ∧ Keeps code n p q op (r.operation op) false := by
  simp only [transparent,Bool.or_eq_true,Bool.and_eq_true] at ok
  exact ⟨congruent first second r (ok.imp_right And.left),congruent first second r (ok.imp_right And.right)⟩

end ViveProofs.Typing.Producer.Observations

namespace ViveProofs.Typing.Producer
open Vive.Core

def StablePolicy (code : Array Instr) (known : Supply := noClaims) := UsesFacts code →
  ∀ pc ∈ List.range code.size, Observations.transparent code known code[pc]!

theorem StablePolicy.more (h : StablePolicy code old) (grow : Supply.Includes old extra) : StablePolicy code extra :=
  fun need pc b => Observations.forward grow (h need pc b)

theorem StablePolicy.legacy (old : UsesFacts code → Every code stable) : StablePolicy code := by
  intro need pc bound
  have hi := List.mem_range.mp bound
  rw [getElem!_pos code pc hi]
  cases eq : code[pc] <;> try rfl
  exact Bool.or_eq_true_iff.mpr (.inl (old need _ _ _ _ (Array.getElem?_eq_some_iff.mpr ⟨hi,eq⟩)))

theorem StablePolicy.aligned {a b : CallFrame.Plan} (h : StablePolicy code known) (need : UsesFacts code)
    (first : Supply.Includes known a.contains) (second : Supply.Includes known b.contains) :
    Observations.Aligned (Vive.Core.Typing.env p d a) (Vive.Core.Typing.env p d b) raw code := by
  intro r pc op y n _ hit
  refine ⟨(Allocation.mayRefuse_eq _ _ _).symm,Observations.transparent_keeps first second r ?_⟩
  obtain ⟨hi,eq⟩ := Array.getElem?_eq_some_iff.mp hit
  simpa only [getElem!_pos code pc hi,eq] using h need pc (List.mem_range.mpr hi)

theorem StablePolicy.agrees {pre plan : CallFrame.Plan} (h : StablePolicy code known)
    (first : Supply.Includes known pre.contains) (second : Supply.Includes known plan.contains) (graph : Allocation.Allocates raw code)
    (best : Vacancies.PrincipalFacts (Vive.Core.Typing.env p d plan) code a) (hit : a pc = some f) (r : ReadMap)
    (source : raw[pc]? = some (.step op y n)) (target : code[pc]? = some (.step (r.operation op) y n)) :
    let src := Vive.Core.Typing.env p d pre
    VacantSuffix.possible (VacantSuffix.analyze raw pre (d.mayRefuse src.withoutErr)) pc op =
      Producer.feasible (Vive.Core.Typing.env p d plan) pc f (r.operation op) := by
  classical
  by_cases need : UsesFacts code
  · exact (h.aligned need first second).feasible graph best hit r source target
  have local_ : Compatible (Vive.Core.Typing.env p d pre) (Vive.Core.Typing.env p d plan) raw code :=
    fun _ _ _ _ _ _ _ => ⟨(Allocation.mayRefuse_eq _ _ _).symm, fun h => (need h).elim⟩
  exact local_.feasible graph best hit r source target

end ViveProofs.Typing.Producer
