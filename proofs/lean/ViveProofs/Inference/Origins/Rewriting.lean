-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Tree
import ViveProofs.Inference.Origins.Header

/-! Each binding edge of transformed syntax already holds in its original lexical scope. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Surface
open Rewrite (Paired Ordered)

def launching (name op target : Token) (site : Site) (call : Expr) :=
  Stmt.bind name none (.propagate op (.spawn target #[.ret site (some call)]))

private theorem launch (r : Rewrite.Statement p x (launching name op target site b)) :
    ∃ a, x = launching name op target site a ∧ Rewrite.Expression p a b := by
  cases r with
  | @bind ann _ _ _ _ opt val =>
    cases ann <;> try cases opt
    cases val with
    | propagate arg =>
      cases arg with
      | spawn size body =>
        obtain ⟨st,rfl,rel⟩ := Paired.single ⟨size,body⟩
        cases rel with | ret val => exact ⟨_,rfl,val⟩

private theorem previous (r : Ordered (Rewrite.Statement p) xs (s :: ys)) :
    ∃ st tail, xs = st :: tail ∧ Rewrite.Statement p st s ∧ Ordered (Rewrite.Statement p) tail ys := by
  cases xs with
  | nil => cases r.1
  | cons st more => exact ⟨st,more,rfl,Ordered.cons.mp r⟩

theorem Block.original (path : Block bs ys k t) (rel : Ordered (Rewrite.Statement p) xs ys) : Block bs xs k t := by
  let stmt := fun bs y k t (_ : Statement bs y k t) => ∀ x, Rewrite.Statement p x y → Statement bs x k t
  let body := fun bs ys k t (_ : Block bs ys k t) => ∀ xs, Ordered (Rewrite.Statement p) xs ys → Block bs xs k t
  refine Block.rec (motive_1 := stmt) (motive_2 := body) ?_ ?_ ?_ ?_ ?_ ?_ path xs rel
  all_goals simp only [stmt,body]; intros
  · rename_i m e x r
    obtain ⟨_,src,rel⟩ := input r m
    exact .value src (e.original rel)
  · rename_i m x r
    exact .declaration (introduce r m)
  · rename_i m _ ih x r
    obtain ⟨_,src,pair⟩ := child r m
    exact .nested src (ih _ (Paired.lists pair))
  · rename_i expr x r
    obtain ⟨_,rfl,rel⟩ := Origins.launch r
    exact .launch (expr.original rel)
  · rename_i ih xs r
    obtain ⟨_,_,rfl,cur,_⟩ := previous r
    exact .head (ih _ cur)
  · rename_i ih xs r
    obtain ⟨_,_,rfl,cur,tail⟩ := previous r
    apply Block.tail
    rw [advance cur]
    exact ih _ tail

/-- Every body edge in the successor has the same site and the same
    binder in the original statement sequence. -/
def From (f g : FunctionDecl) :=
  written f = written g ∧ (∀ ys, g.body = .statements ys →
    ∃ p xs, f.body = .statements xs ∧ Rewrite.Block p xs ys)

theorem From.source (h : From f g) (e : Source (written g) g k t) : Source (written f) f k t := by
  rw [h.1]
  cases e with
  | parameter mem => exact .parameter mem
  | body syntax_ path =>
    obtain ⟨p,_,source,items⟩ := h.2 _ syntax_
    exact .body source (path.original (Paired.lists items))

end ViveProofs.Inference.Origins
