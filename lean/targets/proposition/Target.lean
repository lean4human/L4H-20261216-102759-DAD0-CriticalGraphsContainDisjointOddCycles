import Mathlib

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
      ∀ G : SimpleGraph (Fin n),
        G.chromaticNumber = ((3 * k - 1 : ℕ) : ℕ∞) →
        (∀ H : G.Subgraph, H < ⊤ → H.coe.chromaticNumber < G.chromaticNumber) →
        ∃ (base : Fin k → Fin n) (cycle : (i : Fin k) → G.Walk (base i) (base i)),
          (∀ i, (cycle i).IsCycle ∧ Odd (cycle i).length) ∧
          Pairwise (fun i j =>
            Disjoint {v : Fin n | v ∈ (cycle i).support}
              {v : Fin n | v ∈ (cycle j).support})
