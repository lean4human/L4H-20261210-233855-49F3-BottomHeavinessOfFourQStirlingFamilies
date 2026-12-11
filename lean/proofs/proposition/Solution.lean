-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.QStirling.SaganSwansonBottomHeavy

open D5.S3.Combinatorics.QStirling.SaganSwansonBottomHeavy (S c SB cB claim result)

private theorem qInteger_eq (a : ℕ) :
    SaganSwansonBottomHeavy.qInteger a =
      D5.S0.Certificates.Polynomials.QProductNecessityRefutation.qInteger a := rfl

private theorem typeASecond_eq (n : ℕ) (k : ℤ) :
    SaganSwansonBottomHeavy.S n k = S n k := by
  induction n generalizing k with
  | zero => simp only [SaganSwansonBottomHeavy.S, S]
  | succ n ih => simp only [SaganSwansonBottomHeavy.S, S, qInteger_eq, ih]

private theorem typeAFirst_eq (n : ℕ) (k : ℤ) :
    SaganSwansonBottomHeavy.c n k = c n k := by
  induction n generalizing k with
  | zero => simp only [SaganSwansonBottomHeavy.c, c]
  | succ n ih => simp only [SaganSwansonBottomHeavy.c, c, qInteger_eq, ih]

private theorem typeBSecond_eq (n : ℕ) (k : ℤ) :
    SaganSwansonBottomHeavy.SB n k = SB n k := by
  induction n generalizing k with
  | zero => simp only [SaganSwansonBottomHeavy.SB, SB]
  | succ n ih => simp only [SaganSwansonBottomHeavy.SB, SB, qInteger_eq, ih]

private theorem typeBFirst_eq (n : ℕ) (k : ℤ) :
    SaganSwansonBottomHeavy.cB n k = cB n k := by
  induction n generalizing k with
  | zero => simp only [SaganSwansonBottomHeavy.cB, cB]
  | succ n ih => simp only [SaganSwansonBottomHeavy.cB, cB, qInteger_eq, ih]

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, claim, typeASecond_eq, typeAFirst_eq,
    typeBSecond_eq, typeBFirst_eq] using result
