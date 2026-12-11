import Target

open scoped BigOperators
open Finset

private def successorRel {q : ℕ} (a b : Fin q) : Prop := b.val = (a.val + 1) % q

private instance {q : ℕ} (a b : Fin q) : Decidable (successorRel a b) :=
  inferInstanceAs (Decidable (b.val = (a.val + 1) % q))

private def predecessor {q : ℕ} (hq : 2 ≤ q) (r : Fin q) : Fin q :=
  ⟨if r.val = 0 then q - 1 else r.val - 1, by
    split <;> omega⟩

private theorem rel_iff_pred {q : ℕ} (hq : 2 ≤ q) (a r : Fin q) :
    successorRel a r ↔ a = predecessor hq r := by
  unfold successorRel
  rw [← Fin.val_inj]
  change r.val = (a.val + 1) % q ↔ _ = if r.val = 0 then q - 1 else r.val - 1
  by_cases ha : a.val + 1 < q
  · rw [Nat.mod_eq_of_lt ha]
    split <;> omega
  · have heq : a.val + 1 = q := by omega
    rw [heq, Nat.mod_self]
    split <;> omega

private theorem no_loop {q : ℕ} (hq : 2 ≤ q) (a : Fin q) : ¬ successorRel a a := by
  rw [rel_iff_pred hq]
  intro h
  have hv := congrArg Fin.val h
  change a.val = if a.val = 0 then q - 1 else a.val - 1 at hv
  split at hv <;> omega

private def prefixEvents {q : ℕ} (a b : Fin q) (events : List (Fin q)) :=
  if a = b then b :: events else events

-- The three phases distinguish no events, a first event at the successor of
-- the first letter, and a first event at any other letter.
private def phase {q : ℕ} (b : Fin q) (events : List (Fin q)) (j : Fin 3) : ℕ :=
  if events.IsChain successorRel then
    match events with
    | [] => if j = 0 then 1 else 0
    | r :: _ => if j = (if successorRel b r then 1 else 2) then 1 else 0
  else 0

private theorem labels_prefix {q : ℕ} (a b : Fin q) (l : List (Fin q)) :
    eventLabels (a :: b :: l) = prefixEvents a b (eventLabels (b :: l)) := by
  simp only [eventLabels, prefixEvents]
  split <;> simp_all

private theorem phase_total {q : ℕ} (b : Fin q) (events : List (Fin q)) :
    phase b events 0 + phase b events 1 + phase b events 2 =
      if events.IsChain successorRel then 1 else 0 := by
  cases events with
  | nil => simp [phase]
  | cons r rs =>
    by_cases ht : (r :: rs).IsChain successorRel
    · by_cases hr : successorRel b r <;> simp [phase, ht, hr]
    · simp [phase, ht]

private theorem chooseOne {q : ℕ} (x : Fin q) :
    (∑ a : Fin q, if a = x then (1 : ℕ) else 0) = 1 := by simp

private theorem excludeOne {q : ℕ} (x : Fin q) :
    (∑ a : Fin q, if a = x then (0 : ℕ) else 1) = q - 1 := by
  have h : (∑ a : Fin q, if a = x then (0 : ℕ) else 1) +
      (∑ a : Fin q, if a = x then (1 : ℕ) else 0) = q := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ : Fin q, (1 : ℕ) := by
        apply sum_congr rfl
        intro a _
        by_cases h : a = x <;> simp [h]
      _ = _ := by simp
  rw [chooseOne] at h
  omega

private theorem excludeTwo {q : ℕ} {x y : Fin q} (hxy : x ≠ y) :
    (∑ a : Fin q, if a = x ∨ a = y then (0 : ℕ) else 1) = q - 2 := by
  have h : (∑ a : Fin q, if a = x ∨ a = y then (0 : ℕ) else 1) +
      (∑ a : Fin q, if a = x then (1 : ℕ) else 0) +
      (∑ a : Fin q, if a = y then (1 : ℕ) else 0) = q := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    calc
      _ = ∑ _ : Fin q, (1 : ℕ) := by
        apply sum_congr rfl
        intro a _
        by_cases hx : a = x
        · subst a
          simp [hxy]
        · by_cases hy : a = y <;> simp [hx, hy, hxy.symm]
      _ = _ := by simp
  rw [chooseOne, chooseOne] at h
  omega

-- Count the letters we may prepend to a nonempty word, by the resulting phase.
private theorem phase_step_choice {q : ℕ} (hq : 2 ≤ q) (b : Fin q)
    (events : List (Fin q)) :
    (∑ a : Fin q, phase a (prefixEvents a b events) 0) = (q - 1) * phase b events 0 ∧
    (∑ a : Fin q, phase a (prefixEvents a b events) 1) = phase b events 2 ∧
    (∑ a : Fin q, phase a (prefixEvents a b events) 2) =
      phase b events 0 + q * phase b events 1 + (q - 2) * phase b events 2 := by
  cases events with
  | nil =>
    have hp (a : Fin q) :
        phase a (prefixEvents a b []) 0 = (if a = b then 0 else 1) ∧
        phase a (prefixEvents a b []) 1 = 0 ∧
        phase a (prefixEvents a b []) 2 = (if a = b then 1 else 0) := by
      by_cases hab : a = b
      · subst a
        simp [prefixEvents, phase, no_loop hq b]
      · simp [prefixEvents, phase, hab]
    simp_rw [(hp _).1, (hp _).2.1, (hp _).2.2]
    simp [phase, excludeOne]
  | cons r rs =>
    by_cases ht : (r :: rs).IsChain successorRel
    · by_cases hb : successorRel b r
      · have hpred := (rel_iff_pred hq b r).1 hb
        have hp (a : Fin q) :
            phase a (prefixEvents a b (r :: rs)) 0 = 0 ∧
            phase a (prefixEvents a b (r :: rs)) 1 = 0 ∧
            phase a (prefixEvents a b (r :: rs)) 2 = 1 := by
          by_cases hab : a = b
          · subst a
            simp [prefixEvents, phase, List.isChain_cons_cons, ht, hb, no_loop hq b]
          · have har : ¬ successorRel a r := by rw [rel_iff_pred hq, ← hpred]; exact hab
            simp [prefixEvents, phase, ht, hab, har]
        simp_rw [(hp _).1, (hp _).2.1, (hp _).2.2]
        simp [phase, ht, hb]
      · let c := predecessor hq r
        have hbc : b ≠ c := fun h => hb ((rel_iff_pred hq b r).2 h)
        have hp (a : Fin q) :
            phase a (prefixEvents a b (r :: rs)) 0 = 0 ∧
            phase a (prefixEvents a b (r :: rs)) 1 = (if a = c then 1 else 0) ∧
            phase a (prefixEvents a b (r :: rs)) 2 = (if a = b ∨ a = c then 0 else 1) := by
          by_cases hab : a = b
          · subst a
            simp [prefixEvents, phase, List.isChain_cons_cons, ht, hb, hbc]
          · by_cases hac : a = c
            · have ha := (rel_iff_pred hq a r).2 hac
              subst a
              simp [prefixEvents, phase, ht, hbc.symm, ha]
            · have ha : ¬ successorRel a r := fun h => hac ((rel_iff_pred hq a r).1 h)
              simp [prefixEvents, phase, ht, hab, hac, ha]
        simp_rw [(hp _).1, (hp _).2.1, (hp _).2.2]
        simp [phase, ht, hb, excludeTwo hbc]
    · have hp (a : Fin q) (j : Fin 3) : phase a (prefixEvents a b (r :: rs)) j = 0 := by
        by_cases hab : a = b <;> simp [prefixEvents, phase, List.isChain_cons_cons, hab, ht]
      simp_rw [hp]
      simp [phase, ht]

private noncomputable def phaseCount (q n : ℕ) (j : Fin 3) : ℕ :=
  ∑ w : Fin (n + 1) → Fin q, phase (w 0) (eventLabels (List.ofFn w)) j

private theorem count_partition (q n : ℕ) :
    aCyc q (n + 1) = phaseCount q n 0 + phaseCount q n 1 + phaseCount q n 2 := by
  classical
  unfold aCyc phaseCount
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  have hw := (phase_total (w 0) (eventLabels (List.ofFn w))).symm
  have hp : cycAdmissible q (List.ofFn w) ↔
      (eventLabels (List.ofFn w)).IsChain successorRel := Iff.rfl
  by_cases h : (eventLabels (List.ofFn w)).IsChain successorRel <;>
    simpa only [hp, h, ite_true, ite_false] using hw

private theorem phaseCount_prefix (q n : ℕ) (i : Fin 3) :
    phaseCount q (n + 1) i =
      ∑ w : Fin (n + 1) → Fin q,
        ∑ a : Fin q, phase a (prefixEvents a (w 0) (eventLabels (List.ofFn w))) i := by
  classical
  unfold phaseCount
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1 + 1) => Fin q)).sum_comp
    (fun w => phase (w 0) (eventLabels (List.ofFn w)) i)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro a _
  change phase a (eventLabels (List.ofFn (Fin.cons a w))) i = _
  rw [List.ofFn_cons, List.ofFn_succ (f := w), labels_prefix]

private theorem phase_initial (q : ℕ) :
    phaseCount q 0 0 = q ∧ phaseCount q 0 1 = 0 ∧ phaseCount q 0 2 = 0 := by
  simp [phaseCount, List.ofFn_succ, eventLabels, phase]

private theorem phaseCount_step {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    phaseCount q (n + 1) 0 = (q - 1) * phaseCount q n 0 ∧
    phaseCount q (n + 1) 1 = phaseCount q n 2 ∧
    phaseCount q (n + 1) 2 = phaseCount q n 0 + q * phaseCount q n 1 + (q - 2) * phaseCount q n 2 := by
  classical
  simp only [phaseCount_prefix]
  unfold phaseCount
  constructor
  · simp_rw [(phase_step_choice hq _ _).1, Finset.mul_sum]
  constructor
  · simp_rw [(phase_step_choice hq _ _).2.1]
  · simp_rw [(phase_step_choice hq _ _).2.2, Finset.sum_add_distrib, Finset.mul_sum]

private theorem empty_count (q : ℕ) : aCyc q 0 = 1 := by
  classical
  simp [aCyc, cycAdmissible, eventLabels]

private theorem phaseCount_step_int {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (phaseCount q (n + 1) 0 : ℤ) = ((q : ℤ) - 1) * phaseCount q n 0 ∧
    (phaseCount q (n + 1) 1 : ℤ) = phaseCount q n 2 ∧
    (phaseCount q (n + 1) 2 : ℤ) =
      phaseCount q n 0 + (q : ℤ) * phaseCount q n 1 + ((q : ℤ) - 2) * phaseCount q n 2 := by
  obtain ⟨hu, ha, hb⟩ := phaseCount_step hq n
  refine ⟨?_, by exact_mod_cast ha, ?_⟩
  · simpa only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] using
      congrArg (fun k : ℕ => (k : ℤ)) hu
  · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq, Nat.cast_ofNat] using
      congrArg (fun k : ℕ => (k : ℤ)) hb

private theorem count_recurrence {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (aCyc q (n + 3) : ℤ) =
      (2 * (q : ℤ) - 3) * aCyc q (n + 2) + (-(q : ℤ) ^ 2 + 4 * q - 2) * aCyc q (n + 1)
        - (q : ℤ) * ((q : ℤ) - 1) * aCyc q n := by
  cases n with
  | zero =>
    change (aCyc q (2 + 1) : ℤ) =
      (2 * (q : ℤ) - 3) * aCyc q (1 + 1) + (-(q : ℤ) ^ 2 + 4 * q - 2) * aCyc q (0 + 1)
        - (q : ℤ) * ((q : ℤ) - 1) * aCyc q 0
    simp only [empty_count, count_partition, Nat.cast_add, Nat.cast_one, phaseCount_step_int hq,
      (phase_initial q).1, (phase_initial q).2.1, (phase_initial q).2.2, Nat.cast_zero]
    ring
  | succ n =>
    change (aCyc q ((n + 3) + 1) : ℤ) =
      (2 * (q : ℤ) - 3) * aCyc q ((n + 2) + 1) +
        (-(q : ℤ) ^ 2 + 4 * q - 2) * aCyc q ((n + 1) + 1) - (q : ℤ) * ((q : ℤ) - 1) * aCyc q (n + 1)
    simp only [show n + 3 = (n + 1 + 1) + 1 from rfl, show n + 2 = (n + 1) + 1 from rfl,
      count_partition, Nat.cast_add, phaseCount_step_int hq]
    ring

private noncomputable def phaseSeries (q : ℕ) (i : Fin 3) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (phaseCount q n i : ℚ))

private theorem phaseSeries_step {q : ℕ} (hq : 2 ≤ q) :
    phaseSeries q 0 = (q : PowerSeries ℚ) + ((q : PowerSeries ℚ) - 1) * (PowerSeries.X * phaseSeries q 0) ∧
    phaseSeries q 1 = PowerSeries.X * phaseSeries q 2 ∧
    phaseSeries q 2 = PowerSeries.X *
      (phaseSeries q 0 + (q : PowerSeries ℚ) * phaseSeries q 1 +
        ((q : PowerSeries ℚ) - 2) * phaseSeries q 2) := by
  have hqC : (q : PowerSeries ℚ) = PowerSeries.C (q : ℚ) := by
    simp
  have hq1 : (q : PowerSeries ℚ) - 1 = PowerSeries.C ((q : ℚ) - 1) := by
    rw [map_sub, map_one, ← hqC]
  have hq2 : (q : PowerSeries ℚ) - 2 = PowerSeries.C ((q : ℚ) - 2) := by
    rw [map_sub, map_ofNat, ← hqC]
  constructor
  · ext n
    cases n with
    | zero => rw [hq1, hqC]; simp [phaseSeries, phase_initial]
    | succ n =>
      rw [hq1, hqC]
      simp only [map_add, PowerSeries.coeff_C, Nat.succ_ne_zero, ite_false, PowerSeries.coeff_C_mul]
      simpa [phaseSeries, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)] using
        congrArg (fun k : ℕ => (k : ℚ)) (phaseCount_step hq n).1
  constructor
  · ext n
    cases n with
    | zero => simp [phaseSeries, phase_initial]
    | succ n =>
      simpa [phaseSeries] using congrArg (fun k : ℕ => (k : ℚ)) (phaseCount_step hq n).2.1
  · ext n
    cases n with
    | zero => simp [phaseSeries, phase_initial]
    | succ n =>
      rw [hq2, hqC]
      simp only [PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_C_mul]
      simpa [phaseSeries, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq] using
        congrArg (fun k : ℕ => (k : ℚ)) (phaseCount_step hq n).2.2

private theorem series_formula {q : ℕ} (hq : 2 ≤ q) :
    (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (aCyc q n : ℚ)) *
        ((1 - ((q : PowerSeries ℚ) - 1) * PowerSeries.X) *
          (1 - ((q : PowerSeries ℚ) - 2) * PowerSeries.X - (q : PowerSeries ℚ) * PowerSeries.X ^ 2)))
      = (q : PowerSeries ℚ) * PowerSeries.X *
          (1 - ((q : PowerSeries ℚ) - 3) * PowerSeries.X - ((q : PowerSeries ℚ) - 1) * PowerSeries.X ^ 2) := by
  have hseries : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (aCyc q n : ℚ)) =
      PowerSeries.X * (phaseSeries q 0 + phaseSeries q 1 + phaseSeries q 2) := by
    ext n
    cases n with
    | zero => simp
    | succ n => simp [phaseSeries, count_partition, Nat.cast_add]
  let Q := (q : PowerSeries ℚ)
  let X : PowerSeries ℚ := PowerSeries.X
  let D := 1 - (Q - 2) * X - Q * X ^ 2
  obtain ⟨hu, ha, hb⟩ := phaseSeries_step hq
  have hu' : (1 - (Q - 1) * X) * phaseSeries q 0 = Q := by
    linear_combination hu
  have hb' : phaseSeries q 2 * D = X * phaseSeries q 0 := by
    rw [ha] at hb
    dsimp [D, Q, X]
    linear_combination hb
  rw [hseries, ha]
  change X * (phaseSeries q 0 + X * phaseSeries q 2 + phaseSeries q 2) *
      ((1 - (Q - 1) * X) * D) = Q * X * (1 - (Q - 3) * X - (Q - 1) * X ^ 2)
  dsimp [D] at hb' ⊢
  linear_combination (X * ((1 - (Q - 2) * X - Q * X ^ 2) + (1 + X) * X)) * hu' +
    (X * (1 + X) * (1 - (Q - 1) * X)) * hb'

theorem wishpool_solution : wishpool_target_prop := by
  intro q hq
  refine ⟨empty_count q, ?_, ?_, count_recurrence hq, series_formula hq⟩
  · simpa [(phase_initial q).1, (phase_initial q).2.1, (phase_initial q).2.2] using count_partition q 0
  · calc
      aCyc q 2 = (q - 1) * q + q := by
        simpa [(phaseCount_step hq 0).1, (phaseCount_step hq 0).2.1, (phaseCount_step hq 0).2.2,
          (phase_initial q).1, (phase_initial q).2.1, (phase_initial q).2.2] using count_partition q 1
      _ = q ^ 2 := by
        have h : q - 1 + 1 = q := by omega
        calc
          (q - 1) * q + q = (q - 1 + 1) * q := by rw [Nat.add_mul, one_mul]
          _ = q ^ 2 := by rw [h, pow_two]
