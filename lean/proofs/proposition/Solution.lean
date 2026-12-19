-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229691Strip

open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229691Strip (a result)
open D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical (Canonical)

private theorem hardinA229691_defects_eq {q k : ℕ}
    (H V : Finset (Fin k × Fin k)) (rows : List (Fin k → Fin q)) :
    HardinA229691.defects H V rows = DefectTransfer.defects H V rows := by
  have tail_eq (r : Fin k → Fin q) (rs : List (Fin k → Fin q)) :
      HardinA229691.tailDefects H V r rs = DefectTransfer.tailDefects H V r rs := by
    induction rs generalizing r with
    | nil => rfl
    | cons t ts ih =>
      simp only [HardinA229691.tailDefects, DefectTransfer.tailDefects, ih,
        HardinA229691.bondDefects, DefectTransfer.bondDefects]
  cases rows with
  | nil => rfl
  | cons r rs =>
    simp only [HardinA229691.defects, DefectTransfer.defects, tail_eq,
      HardinA229691.bondDefects, DefectTransfer.bondDefects]

private theorem hardinA229691_count_eq (n : ℕ) : HardinA229691.count n = a n := by
  have horizontal_eq : HardinA229691.horizontal = HardinA229583StripData.horizontal := by
    decide +kernel
  have antidiagonal_eq :
      HardinA229691.antidiagonal = HardinA229583StripData.antidiagonal := by
    decide +kernel
  unfold HardinA229691.count a
  -- The two filters carry different decidability instances. `congr` reduces the
  -- equality to the two predicates and closes the instance goal by subsingletons.
  congr 2
  simp only [horizontal_eq, antidiagonal_eq,
    hardinA229691_defects_eq, HardinA229691.Canonical, Canonical]

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  simpa only [hardinA229691_count_eq] using result n
