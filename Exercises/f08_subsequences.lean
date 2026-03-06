import ProofsWithLean.Lib
setup_env

open m154
/-
# File 8: Subsequences, cluster points and Cauchy sequences.
-/

/-
This file continues the study of elementary real analysis, covering
subsequences, cluster points and Cauchy sequences. There are no new Lean commands
to learn. However, the exercises are on the whole a little more difficult
mathematically than in File 7. It is therefore pointless to work on this file
if file 7 is not firmly understood.

Some potentially useful lemmas are recalled. The commands `Since` and
`It suffices to prove that` and the justification `since` for computation steps
know the lemma

`∀ x y |x| ≤ y ↔ -y ≤ x ∧ x ≤ y`

The command `We compute` and the justification `by computation` know the lemmas

`∀ x y, |x + y| ≤ |x| + |y|`

`∀ x y z, |x - y| ≤ |x - z| + |z - y|`

`∀ x y, |x - y| = |y - x|`

`∀ p q r, r ≥ max p q  ⇒ r ≥ p ∧ r ≥ q`

`∀ p q, max p q ≥ p`

`∀ p q, max p q ≥ q`


We also recall the definition:

`u tends to l : ∀ ε > 0, ∃ N, ∀ n ≥ N, |u n - l| ≤ ε`

Given a function `φ : ℕ → ℕ`, we say that `φ is an extraction` if it is
increasing:
`∀ n m, n < m → φ n < φ m`

The commands `Since` and `It suffices to prove that` and the `since`
justification of the computation steps know the following lemma (its proof is
an immediate induction).

`φ is an extraction ⇒ ∀ n, n ≤ φ n`

as well as the result

`u tends to l ∧ u tends to l' ⇒ l = l `

proven in the previous file.

For the following exercise, it's also useful to remember that the notation
`∃ n ≥ N, P n` is short for `∃ n, n ≥ N ∧ P n`.
-/

Exercise-lemma extraction_superieur
  "08.1 If `φ` is an extraction then it takes arbitrarily large value
        for arbitrarily large indices."
  Given: {φ : ℕ → ℕ}
  Assume: (h : φ is an extraction)
  Conclusion: ∀ N N', ∃ n ≥ N', φ n ≥ N
Proof:
  Fix N N'
  We discuss depending on whether N' < N or N' ≥ N
  Assume h4: N' < N
  It suffices to prove that ∃ n, n ≥ N' ∧ φ n ≥ N
  Let's prove that N works
  Since φ is an extraction we get h5 : N ≤ φ N
  Since N' < N we get h6 : N' ≤ N
  Since N ≤ φ N and N' ≤ N we conclude that N ≥ N' ∧ φ N ≥ N
  Assume h1 : N' ≥ N
  It suffices to prove that ∃ n, n ≥ N' ∧ φ n ≥ N
  Let's prove that N' works
  Since φ is an extraction we get h2 : N' ≤ φ N'
  Since N' ≥ N and N' ≤ φ N' we get h3 : N ≤ φ N'
  Since N' ≥ N' and N ≤ φ N' we conclude that N' ≥ N' ∧ φ N' ≥ N
QED

/-
The preceding exercise is an exercise-lemma, so you can invoke it implicitly in
the following proofs.

A real `a` is a cluster point of a sequence `u` if there exists a sequence
extracted from `u` that tends to `a`:

`a is a cluster point of u : ∃ φ, φ is an extraction ∧ (u ∘ φ) tends to a'
-/

Exercise-lemma cluster_pt_values
  "08.2 If `a` is a cluster point of `u` then there are values of
  `u` arbitrarily close to `a` for arbitrarily large indices."
  Given: {u : ℕ → ℝ} {a : ℝ}
  Assume: (hyp : a is a cluster point of u)
  Conclusion: ∀ ε > 0, ∀ N, ∃ n ≥ N, |u n - a| ≤ ε
Proof:
  Fix ε : ℝ
  Assume ε_pos : ε > 0
  Since a is a cluster point of u we get φ such that hφ : φ is an extraction and hφ' : (u ∘ φ) tends to a
  Since (u ∘ φ) tends to a and ε > 0 we get N₁ such that hN₁ : ∀ n ≥ N₁, |(u ∘ φ) n - a| ≤ ε
  Fix P : ℕ
  Since φ is an extraction we get h: ∃ R ≥ N₁, φ R ≥ P
  Since ∃ R ≥ N₁, φ R ≥ P we get R such that hR : R ≥ N₁ and hR' : φ R ≥ P
  It suffices to prove that ∃ n, n ≥ P ∧ |u n - a| ≤ ε
  Let's prove that φ R works
  It suffices to prove that φ R ≥ P ∧ |u (φ R) - a| ≤ ε
  Since R ≥ N₁ and ∀ n ≥ N₁, |(u ∘ φ) n - a| ≤ ε we get hN₁' : |(u ∘ φ) R - a| ≤ ε
  Since |(u ∘ φ) R - a| ≤ ε we get hN₁'' : |u (φ R) - a| ≤ ε
  Since φ R ≥ P and |u (φ R) - a| ≤ ε we conclude that φ R ≥ P ∧ |u (φ R) - a| ≤ ε
QED

Exercise-lemma limit_extraction_of_limit
  "08.3 If `u` tends to `l` then all its subsequences tend to `l`."
  Given: {u : ℕ → ℝ} {φ : ℕ → ℕ} {l : ℝ}
  Assume: (h : u tends to l) (hφ : φ is an extraction)
  Conclusion:  u ∘ φ tends to l
Proof:
  Fix ε : ℝ
  Assume ε_pos : ε > 0
  Since u tends to l and ε > 0 we get N such that hN : ∀ n ≥ N, |u n - l| ≤ ε
  It suffices to prove that ∃ N, ∀ n ≥ N, |(u ∘ φ) n - l| ≤ ε
  Let's prove that N works
  Fix n : ℕ
  Assume hn : n ≥ N
  Since φ is an extraction we get hφn : n ≤ φ n
  Since n ≥ N and n ≤ φ n we get hφn' : φ n ≥ N
  Since ∀ n ≥ N, |u n - l| ≤ ε and φ n ≥ N we get hN' : |u (φ n) - l| ≤ ε
  Since |u (φ n) - l| ≤ ε we conclude that |(u ∘ φ) n - l| ≤ ε
QED

Exercise-lemma cluster_pt_lim
  "08.4 If a sequence `u` tends to `l` then it has no other cluster point."
  Given: {u : ℕ → ℝ} {l a : ℝ}
  Assume: (hl : u tends to l) (ha : a is a cluster point of u)
  Conclusion: a = l
Proof:
  Since a is a cluster point of u we get φ such that hφ : φ is an extraction and hφ' : (u ∘ φ) tends to a
  Since u tends to l and φ is an extraction we get hφ'' : (u ∘ φ) tends to l
  Since (u ∘ φ) tends to a and (u ∘ φ) tends to l we conclude that a = l
QED

/-
A sequence `u` is Cauchy if its values are arbitrarily close to each other for
sufficiently large indices:

`u is Cauchy : ∀ ε > 0, ∃ N, ∀ p ≥ N, ∀ q ≥ N, |u p - u q| ≤ ε`
-/

Exercise-lemma cauchy_of_tendsto
  "08.5 If a sequence `u` converges then it is Cauchy."
  Given: {u : ℕ → ℝ}
  Assume:
  Conclusion: (∃ l, u tends to l) → u is Cauchy
Proof:
  sorry
QED

/-
In the following exercise, we can use the statement proven above:

`a is a cluster point of u ⇒ ∀ ε > 0, ∀ N, ∃ n ≥ N, |u n - a| ≤ ε`
-/

Exercise "08.6
  If a Cauchy sequence `u` admits a cluster point `l` then it tends to `l`."
  Given: (u : ℕ → ℝ) (l : ℝ)
  Assume: (hu : u is Cauchy) (hl :  l is a cluster point of u)
  Conclusion: u tends to l
Proof:
  sorry
QED
