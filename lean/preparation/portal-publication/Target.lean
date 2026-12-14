import Mathlib

open SimpleGraph
open scoped Sym2

def soltesGeneratedN (t : ℕ) : ℕ := 18 * t^2

def soltesGeneratedK (t : ℕ) : ℕ := 3 * t^2 - 1

def soltesGeneratedR (t : ℕ) : ℕ := 6 * t^2

def soltesGeneratedB (t : ℕ) : ℕ := 9 * t^2 - 3*t

abbrev BouquetVertex (k n r : ℕ) :=
  Option ((Fin k × Fin (n-1)) ⊕ Fin r)

def bouquetAt {k n r : ℕ} (branch : Fin k) (j : Fin n) : BouquetVertex k n r :=
  if atHub : j.val = 0 then none
  else some (Sum.inl (branch,⟨j.val-1,by have := j.isLt; omega⟩))

def bouquet {k n r : ℕ} : SimpleGraph (BouquetVertex k n r) :=
  SimpleGraph.fromEdgeSet {edge | 
    (∃ (branch : Fin k) (x y : Fin n), (cycleGraph n).Adj x y ∧
      edge = s(bouquetAt branch x,bouquetAt branch y)) ∨
    ∃ j : Fin r, edge = s(none,some (Sum.inr j))}

def bouquetRemoved {k n r : ℕ} (j : Fin n) (branches : Finset (Fin k)) :
    Finset (BouquetVertex k n r) :=
  branches.image (fun branch => bouquetAt branch j)

def bouquetAfter {k n r : ℕ} (j : Fin n) (branches : Finset (Fin k)) :
    SimpleGraph {v : BouquetVertex k n r // v ∉ bouquetRemoved j branches} :=
  bouquet.induce {v | v ∉ bouquetRemoved j branches}

noncomputable def doubledWiener {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ v : V, ∑ w : V, G.dist v w

def wishpool_target_prop : Prop :=
  ∀ t : ℕ, 0 < t →
    let n := soltesGeneratedN t
    let k := soltesGeneratedK t
    let r := soltesGeneratedR t
    ∃ b : Fin n, b.val = soltesGeneratedB t ∧
      (bouquet (k := k) (n := n) (r := r)).Connected ∧
      (∀ removed : Finset (Fin k),
        (bouquetAfter (r := r) b removed).Connected ∧
        doubledWiener (bouquetAfter (r := r) b removed) = doubledWiener (bouquet (k := k) (n := n) (r := r))) ∧
      (bouquetAfter (r := r) b (Finset.univ : Finset (Fin k))).IsTree
