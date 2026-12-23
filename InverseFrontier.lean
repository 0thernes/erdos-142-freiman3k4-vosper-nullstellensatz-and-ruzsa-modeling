import InverseFrontier.Core
import InverseFrontier.NullstellensatzCW
import InverseFrontier.FreimanVosperPollard
import InverseFrontier.RuzsaModelingAndEnergy
import InverseFrontier.GameCerts
import InverseFrontier.AffineOvalsAndPositionalGames
import InverseFrontier.NonVacuityAndControls

/-!
# InverseFrontier — Root Module

Zero-Mathlib Lean 4.36.0 four-pillar sovereign formalization suite:
- Pillar 1 (`InverseFrontier.NullstellensatzCW`): Multivariate Combinatorial Nullstellensatz,
  Cauchy–Davenport, Erdős–Heilbronn, Chevalley–Warning, and all-`n` Erdős–Ginzburg–Ziv.
- Pillar 2 (`InverseFrontier.FreimanVosperPollard`): Pollard `t`-fold sumset theorem,
  Vosper inverse Cauchy–Davenport, Kneser cyclic sumset theorem (DeVos descent), and
  Freiman `3k - 4` theorem over `ℤ`.
- Pillar 3 (`InverseFrontier.RuzsaModelingAndEnergy`): Ruzsa all-`s` modeling lemma,
  universal `k`-AP-free transfer, Katz–Koester energy boost, Schoen–Shkredov higher-energy
  hierarchy, and explicit `REDUCTION_ONLY` Erdős #142 Ruzsa–KM bridge.
- Pillar 4 (`InverseFrontier.AffineOvalsAndPositionalGames` + `InverseFrontier.GameCerts`):
  All-odd-prime exact affine oval theorem `arc(AG(2, p)) = p + 1`, Qvist tangent parity,
  `AG(2, 2)` hyperoval contrast, general Hales–Jewett/Beck Pairing Strategy Theorem, and
  pure-kernel positional-game phase inversions (`M_BF(3) = 10`, cyclic 4-AP `7 → 8 → 9`
  non-monotonicity, and the `Z/7Z–Z/8Z–Z/9Z` Fano-skewed vs 4-AP triple phase inversion &
  density paradox).
- Controls (`InverseFrontier.NonVacuityAndControls`): Five sharp boundary controls and
  non-vacuity witnesses across all four pillars.
-/
