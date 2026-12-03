-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Tree

/-!
# The public tree of a lexical execution

Each constructor records a step of the existing lexical relation.
The recursive premise for a call records the selected helper's
execution before the caller's remaining actions.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference Marked

inductive Records {p : Program} {supply : Supply σ} :
    ∀ {name args past m h ok out n k}, Runs p supply name args past m h ok out n k → Tree σ → Prop where
  | external (missing) (use_) : Records (.external missing use_) .external
  | done (signal) : Records (.done signal) .done
  | call {sub : Runs p supply name args [] m h ok out n k}
      {tail : Runs p supply caller xs (prior ++ [answer name args ok out]) n k bit result after_ state} (req)
      (child : Records sub body) (later : Records tail tree) :
      Records (.call req sub tail) (.response (answer name args ok out) body n k tree)
  | release {tail : Runs p supply name args (prior ++ [Exchange.release (some v)]) (Reference.release v m) h ok out n k}
      (signal) (more : Records tail tree) :
      Records (Runs.release (value := v) (m := m) (h := h) signal tail)
        (.primitive (.release (some v)) (Reference.release v m) h tree)
  | item {tail : Runs p supply name args (prior ++ [reply]) m h ok out n k} (signal) (effect) (more : Records tail tree) :
      Records (Runs.item (reply := reply) (m := m) (h := h) signal effect tail) (.primitive reply m h tree)
  | text {tail : Runs p supply name args (prior ++ [Exchange.textEq x y bit]) m h ok out n k}
      (signal) (effect) (more : Records tail tree) :
      Records (Runs.text (x := x) (y := y) (bit := bit) (m := m) (h := h) signal effect tail)
        (.primitive (.textEq x y bit) m h tree)

theorem Runs.records (r : Runs p supply name args past m h ok out n k) : ∃ t, Records r t := by
  induction r with
  | external a b => exact ⟨_,.external a b⟩
  | done signal => exact ⟨_,.done signal⟩
  | call req _ _ sub rest =>
    obtain ⟨_,first⟩ := sub
    obtain ⟨_,more⟩ := rest
    exact ⟨_,.call req first more⟩
  | release req _ rest =>
    obtain ⟨_,more⟩ := rest
    exact ⟨_,.release req more⟩
  | item req effect _ rest =>
    obtain ⟨_,more⟩ := rest
    exact ⟨_,.item req effect more⟩
  | text req effect _ rest =>
    obtain ⟨_,more⟩ := rest
    exact ⟨_,.text req effect more⟩

def RecordsOf (p : Program) (supply : Supply σ) (name : String) (args : Slots) (prior : List Exchange) (m : Memory) (h : σ)
    (ok : Bool) (out : Slots) (n : Memory) (k : σ) (tree : Tree σ) :=
  ∃ execution : Runs p supply name args prior m h ok out n k, Records execution tree

namespace RecordsOf

theorem call {p : Program} (request : p.Next name args prior (.request (.procedure target) actual))
    (child : RecordsOf p supply target actual [] m h bit response n k body)
    (later : RecordsOf p supply name args (prior ++ [answer target actual bit response]) n k ok out after_ state tail) :
    RecordsOf p supply name args prior m h ok out after_ state (.response (answer target actual bit response) body n k tail) := by
  obtain ⟨_,body⟩ := child
  obtain ⟨_,more⟩ := later
  exact ⟨_,.call request body more⟩

theorem release {p : Program} (request : p.Next name args prior (.request .release #[some v]))
    (more : RecordsOf p supply name args (prior ++ [.release (some v)]) (Reference.release v m) h ok out n k tail) :
    RecordsOf p supply name args prior m h ok out n k (.primitive (.release (some v)) (Reference.release v m) h tail) := by
  obtain ⟨_,next⟩ := more
  exact ⟨_,.release request next⟩

theorem item {p : Program} (request : p.Next name args prior (.request (.item i) #[x,y])) (step : Exchange.replace i x y = some r)
    (more : RecordsOf p supply name args (prior ++ [r]) m h ok out n k tail) :
    RecordsOf p supply name args prior m h ok out n k (.primitive r m h tail) := by
  obtain ⟨_,next⟩ := more
  exact ⟨_,.item request step next⟩

theorem text {p : Program} (request : p.Next name args prior (.request .textEq #[x,y])) (step : equalText m x y = some b)
    (more : RecordsOf p supply name args (prior ++ [.textEq x y b]) m h ok out n k tail) :
    RecordsOf p supply name args prior m h ok out n k (.primitive (.textEq x y b) m h tail) := by
  obtain ⟨_,next⟩ := more
  exact ⟨_,.text request step next⟩

end RecordsOf

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
