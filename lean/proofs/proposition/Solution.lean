import Target
import P6A00.Lemmas

open PowerSeries

theorem wishpool_solution : wishpool_target_prop := by
  intro a b c ha hb hc hab n
  change 0 <= coeff n (tripodTrunc 1 1 1 a b c n)
  rcases hab with ha1 | hb1
  · subst ha1
    have hswap := trunc_swap 1 b c n
    rw [hswap]
    exact coeff_b_one_nonneg b c hb hc n
  · subst hb1
    exact coeff_b_one_nonneg a c ha hc n

