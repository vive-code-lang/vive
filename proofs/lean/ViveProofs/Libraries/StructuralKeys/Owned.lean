-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Fold

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

namespace Owned

def orderCode (name : String) : List Instr :=
  [.step (.borrow 3 0 ⟨false,[]⟩) 1 1,
   .step (.borrow 4 1 ⟨false,[]⟩) 2 2,
   .step (.call name [] [3, 4, 2] []) 5 5,
   .ret true,
   .ret false,
   .step (.endLoans [3, 4]) 3 3]

def equalCodeFrom (initial : UInt64) (name : String) : List Instr :=
  [.step (.borrow 2 0 ⟨false,[]⟩) 1 1,
   .step (.borrow 3 1 ⟨false,[]⟩) 2 2,
   .step (.set 4 (.lit initial)) 3 3,
   .step (.call name [] [2, 3, 4] []) 7 7,
   .step (.cmp .eq (.reg 4) (.lit 1)) 5 6,
   .ret true,
   .ret false,
   .step (.endLoans [2, 3]) 4 4]

abbrev equalCode := equalCodeFrom 1

def hashCode (name : String) : List Instr :=
  [.step (.borrow 2 0 ⟨false,[]⟩) 1 1,
   .step (.call name [] [2, 1] []) 4 4,
   .ret true,
   .ret false,
   .step (.endLoans [2]) 2 2]

def both (x y : Value) : Slots := #[some x,some y]
def triple (x y : Value) (r : UInt64) : Slots := #[some x,some y,word r]
def operand (x : Value) (r : UInt64) : Slots := #[some x,word r]

def Ordered (p : Checked) (q : CheckedProc) (k : Plan) :=
  ∀ pol m x y, k.Ready x → k.Ready y → ∃ fuel r,
    Returns p pol fuel (Machine.frame q (triple x y 1)) m true (triple x y r) m ∧ Rank k.order x y r

def Equal (p : Checked) (q : CheckedProc) (k : Plan) :=
  ∀ pol m x y, k.Ready x → k.Ready y → ∃ fuel,
    Returns p pol fuel (Machine.frame q (both x y)) m (k.same x y) (both x y) m

def Hashed (p : Checked) (q : CheckedProc) (k : Plan) :=
  ∀ pol m x, k.Ready x → ∀ state, ∃ fuel,
    Returns p pol fuel (Machine.frame q (operand x state)) m true (operand x (k.hash x)) m

private def bank (x y : Value) : Bank := (Bank.empty.set 0 (some x)).set 1 (some y)

theorem integer (body : Body q (Keys.Integer.code r false) 2) : Ordered p q (.atom (.integer r)) :=
  fun _ _ _ _ a b => Keys.Integer.compare (borrowed:=false) body a b

theorem octet (body : Body q (Keys.Integer.code IntDomain.octet.rep false) 2) : Ordered p q (.atom .octet) := by
  rintro pol m _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  obtain ⟨fuel,r,run_,rank⟩ := Keys.Integer.compare (p:=p) (pol:=pol) (m:=m) body (.octet a) (.octet b)
  exact ⟨fuel,r,run_,Answer.octet (op:=.order) rank⟩

theorem integerEqual (body : Body q (Keys.Integer.equalCode r false) 2) : Equal p q (.atom (.integer r)) :=
  fun _ _ _ _ a b => Keys.Integer.equal (borrowed:=false) body a b

theorem octetEqual (body : Body q (Keys.Integer.equalCode IntDomain.octet.rep false) 2) : Equal p q (.atom .octet) := by
  rintro pol m _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  simpa [Plan.same,Atom.number,Keys.value,ObjectCodec.raw?,IntDomain.decode_octet] using
    integerEqual (p:=p) body pol m _ _ (.octet a) (.octet b)

theorem ordered (t : Target p) (child : Related .order p t.proc k) (body : Body q (orderCode t.name) 2) :
    Ordered p q k := by
  intro pol m x y a b
  obtain ⟨fuel,r,run_,rank⟩ := child pol m x y a b
  have out : Produces p pol (Machine.frame q (triple x y 1)) m (Post.exact true (triple x y r) m) := by
    refine Produces.start body (n := 5) (s := (bank x y).put 2 1) ?_ rfl
    refine At.borrow (body.site 0) x rfl ?_
    refine At.borrow (body.site 1) y rfl ?_
    refine At.call t (body.site 2) (·.put 2 r) run_ rfl (restore_set rfl) ?_
    refine At.endLoans (body.site 5) rfl ?_
    exact At.finish (body.site 3) (triple x y r) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨n,ran⟩ := Produces.returns out
  exact ⟨n,r,ran,rank⟩

theorem equalFrom (t : Target p) (child : RelatedFrom initial .equality p t.proc k)
    (body : Body q (equalCodeFrom initial t.name) 3) :
    Equal p q k := by
  intro pol m x y a b
  obtain ⟨fuel,r,run_,answer⟩ := child pol m x y a b
  apply Produces.returns
  refine Produces.start body (n := 5) (s := bank x y) ?_ rfl
  refine At.borrow (body.site 0) x rfl ?_
  refine At.borrow (body.site 1) y rfl ?_
  refine At.set (body.site 2) initial rfl ?_
  refine At.call t (body.site 3) (·.put 4 r) run_ rfl (restore_set rfl) ?_
  refine At.endLoans (body.site 7) rfl ?_
  refine At.eq (body.site 4) r rfl ?_ ?_
  · intro hit
    exact At.finish (body.site 5) (both x y) rfl ⟨(answer.tied.mp hit).symm,rfl,rfl⟩
  · intro miss
    have diff : k.same x y = false := Bool.eq_false_iff.mpr (fun same => miss (answer.tied.mpr same))
    exact At.finish (body.site 6) (both x y) rfl ⟨diff.symm,rfl,rfl⟩

theorem equal (t : Target p) (child : Related .equality p t.proc k) (body : Body q (equalCode t.name) 3) :
    Equal p q k := equalFrom t child body

theorem hashed (t : Target p) (child : Hashing p t.proc k) (body : Body q (hashCode t.name) 1) : Hashed p q k := by
  intro pol m x a state
  obtain ⟨fuel,run_⟩ := child pol m x a state
  let h := k.hash x
  apply Produces.returns
  refine Produces.start body (n := 3) (s := (Bank.empty.set 0 (some x)).put 1 state) ?_ rfl
  refine At.borrow (body.site 0) x rfl ?_
  refine At.call t (body.site 1) (·.put 1 h) run_ rfl (restore_set rfl) ?_
  refine At.clear (body.site 4) 2 rfl ?_
  exact At.finish (body.site 2) (operand x h) rfl ⟨rfl,rfl,rfl⟩

end Owned

end ViveProofs.Libraries.StructuralKeys
