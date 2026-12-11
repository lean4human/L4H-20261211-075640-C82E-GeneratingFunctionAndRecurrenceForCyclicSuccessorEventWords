import Mathlib

/-- Section 1: the list of labels of the equality events of a word, i.e. the letters
`w_i` at indices `i < n` with `w_i = w_{i+1}`, listed in increasing order of `i`
(overlapping pairs retained). -/
def eventLabels {α : Type} [DecidableEq α] : List α → List α
  | a :: b :: t => if a = b then a :: eventLabels (b :: t) else eventLabels (b :: t)
  | _ => []

/-- Section 1: a word over `𝒜_q = {0,…,q-1}` is admissible if each event label after
the first is the preceding label plus one modulo `q`. -/
def cycAdmissible (q : ℕ) (l : List (Fin q)) : Prop :=
  List.IsChain (fun a b : Fin q => b.val = (a.val + 1) % q) (eventLabels l)

/-- Section 1: `a_q(n)`, the number of admissible words of length `n` (with `a_q(0) = 1`). -/
noncomputable def aCyc (q n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : Fin n → Fin q => cycAdmissible q (List.ofFn w))).card

def wishpool_target_prop : Prop :=
  ∀ q : ℕ, 2 ≤ q →
    aCyc q 0 = 1 ∧ aCyc q 1 = q ∧ aCyc q 2 = q ^ 2 ∧
    (∀ n : ℕ, (aCyc q (n + 3) : ℤ) =
        (2 * (q : ℤ) - 3) * aCyc q (n + 2) + (-(q : ℤ) ^ 2 + 4 * q - 2) * aCyc q (n + 1)
          - (q : ℤ) * ((q : ℤ) - 1) * aCyc q n) ∧
    (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (aCyc q n : ℚ)) *
        ((1 - ((q : PowerSeries ℚ) - 1) * PowerSeries.X) *
          (1 - ((q : PowerSeries ℚ) - 2) * PowerSeries.X - (q : PowerSeries ℚ) * PowerSeries.X ^ 2))
      = (q : PowerSeries ℚ) * PowerSeries.X *
          (1 - ((q : PowerSeries ℚ) - 3) * PowerSeries.X - ((q : PowerSeries ℚ) - 1) * PowerSeries.X ^ 2))
