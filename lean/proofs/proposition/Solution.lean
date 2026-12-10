-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229691Strip

open D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229691Strip (a result)

private theorem hardinA229691_count_eq (n : ℕ) : HardinA229691.count n = a n := by
  unfold HardinA229691.count a
  apply congrArg Finset.card
  apply Finset.ext
  intro A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  simpa only [hardinA229691_count_eq] using result n
