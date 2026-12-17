import Mathlib

def wishpool_target_prop : Prop :=
  let primorial : ℕ → ℕ := fun k =>
    (Finset.range k).prod (Nat.nth Nat.Prime)
  let gapValues : ℕ → Finset ℕ := fun k =>
    let n := primorial k
    let residues :=
      ((Finset.range n).filter (fun a => 0 < a ∧ Nat.Coprime a n)).sort (· ≤ ·)
    let internalGaps := (List.zipWith (fun a b => b - a) residues residues.tail).toFinset
    -- At each positive index the last residue and the next first residue differ by 2.
    insert 2 internalGaps
  ∀ k : ℕ, 1 < k →
    -- The one-indexed preceding prime is the zero-indexed (k - 2)-nd prime.
    ∀ t : ℕ, 0 < t → Even t → t ≤ 2 * Nat.nth Nat.Prime (k - 2) → t ∈ gapValues k
