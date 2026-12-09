import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Perm

/-- The integer value of a position or letter in the ordered alphabet
    -n, ..., -1, 1, ..., n. -/
def BrentiSentinelliSignedWachs.letter {n : ℕ} (i : Fin (2 * n)) : ℤ :=
  if i.val < n then (i.val : ℤ) - (n : ℤ) else (i.val : ℤ) - (n : ℤ) + 1

/-- Sign reversal reverses the ordered alphabet. -/
def BrentiSentinelliSignedWachs.IsSigned {n : ℕ}
    (w : Equiv.Perm (Fin (2 * n))) : Prop :=
  ∀ i : Fin (2 * n), w i.rev = (w i).rev

/-- Each pair of consecutive positive letters starting at an odd letter has
    inverse positions at integer distance one. -/
def BrentiSentinelliSignedWachs.HasAdjacentPairs {n : ℕ}
    (w : Equiv.Perm (Fin (2 * n))) : Prop :=
  ∀ a b : Fin (2 * n), 0 < BrentiSentinelliSignedWachs.letter a →
    BrentiSentinelliSignedWachs.letter a % 2 = 1 →
    BrentiSentinelliSignedWachs.letter b = BrentiSentinelliSignedWachs.letter a + 1 →
    Int.natAbs (BrentiSentinelliSignedWachs.letter (w.symm a) -
      BrentiSentinelliSignedWachs.letter (w.symm b)) = 1

abbrev BrentiSentinelliSignedWachs (n : ℕ) :=
  {w : Equiv.Perm (Fin (2 * n)) //
    BrentiSentinelliSignedWachs.IsSigned w ∧ BrentiSentinelliSignedWachs.HasAdjacentPairs w}

/-- Count entries at least q in the first p positions of the full signed word. -/
def BrentiSentinelliSignedWachs.prefixCount {n : ℕ} (w : BrentiSentinelliSignedWachs n)
    (p : Fin (2 * n + 1)) (q : Fin (2 * n)) : ℕ :=
  (Finset.univ.filter fun i : Fin (2 * n) => i.val < p.val ∧ q ≤ w.val i).card

/-- The induced strong Bruhat order via the type-A prefix criterion and
    the type-B order embedding (Proposition 2.6). -/
instance BrentiSentinelliSignedWachs.instPreorder (n : ℕ) :
    Preorder (BrentiSentinelliSignedWachs n) where
  le u v := ∀ p q, BrentiSentinelliSignedWachs.prefixCount u p q ≤
    BrentiSentinelliSignedWachs.prefixCount v p q
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ huv hvw p q := (huv p q).trans (hvw p q)

noncomputable instance BrentiSentinelliSignedWachs.instLocallyFiniteOrder (n : ℕ) :
    LocallyFiniteOrder (BrentiSentinelliSignedWachs n) :=
  LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _

/-- The integer-valued Möbius function on signed Wachs permutations. -/
noncomputable def BrentiSentinelliSignedWachs.mobius {n : ℕ}
    (u v : BrentiSentinelliSignedWachs n) : ℤ := by
  classical
  exact IncidenceAlgebra.mu ℤ u v

/-- Brenti–Sentinelli, Conjecture 6.2. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n → ∀ u v : BrentiSentinelliSignedWachs n, u ≤ v →
    BrentiSentinelliSignedWachs.mobius u v ∈ ({-1, 0, 1} : Set ℤ)
