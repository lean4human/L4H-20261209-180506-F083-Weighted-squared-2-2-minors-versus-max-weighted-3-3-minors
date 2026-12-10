import Mathlib

-- Source: p_{ij} = x_i y_j - x_j y_i (note.tex, Section 1).
def pMinor {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) : ℝ :=
  x i * y j - x j * y i

-- Source: q_{ijk} = det of the 3x3 matrix with rows x, y, z restricted to columns i, j, k.
noncomputable def qMinor {n : ℕ} (x y z : Fin n → ℝ) (i j k : Fin n) : ℝ :=
  Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]

-- Theorem 1 (thm:main): weighted pair minors bounded by triple-maximum-weighted triple minors.
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ (x y z : Fin n → ℝ),
      (∑ t, z t ^ 2) = 1 →
      (∑ t, z t * x t) = 0 →
      (∑ t, z t * y t) = 0 →
      ∀ (a : Fin n → Fin n → ℝ), (∀ i j, i ≠ j → a i j = a j i) →
        (∑ i : Fin n, ∑ j : Fin n,
            if i < j then a i j * pMinor x y i j ^ 2 else 0)
          ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            if i < j ∧ j < k then
              max (max (a i j) (a i k)) (a j k) * qMinor x y z i j k ^ 2
            else 0
