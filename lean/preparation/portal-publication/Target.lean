import Mathlib

def HardinA229691.horizontal : Finset (Fin 5 × Fin 5) :=
  Finset.univ.image fun j : Fin 4 => (j.castSucc, j.succ)

def HardinA229691.antidiagonal : Finset (Fin 5 × Fin 5) :=
  Finset.univ.image fun j : Fin 4 => (j.succ, j.castSucc)

/-- Count matching colours along the given pairs of column indices. -/
def HardinA229691.bondDefects {q k : ℕ}
    (edges : Finset (Fin k × Fin k)) (r t : Fin k → Fin q) : ℕ :=
  (edges.filter fun edge => r edge.1 = t edge.2).card

def HardinA229691.tailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    (Fin k → Fin q) → List (Fin k → Fin q) → ℕ
  | _, [] => 0
  | r, t :: ts => HardinA229691.bondDefects V r t + HardinA229691.bondDefects H t t +
      HardinA229691.tailDefects H V t ts

def HardinA229691.defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (Fin k → Fin q) → ℕ
  | [] => 0
  | r :: rs => HardinA229691.bondDefects H r r + HardinA229691.tailDefects H V r rs

/-- Every smaller colour has already appeared in the chosen order. -/
def HardinA229691.Canonical {C : Type*} [LT C] {k : ℕ} (A : C → Fin k) : Prop :=
  ∀ i b, b < A i → ∃ j, j < i ∧ A j = b

/-- A229691 counts arrays with exactly two defects in row-major canonical form. -/
def HardinA229691.count (n : ℕ) : ℕ :=
  letI : DecidablePred (fun A : Fin n × Fin 5 → Fin 3 =>
    @HardinA229691.Canonical (Fin n × Fin 5)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A) :=
    fun _ => by unfold HardinA229691.Canonical; infer_instance
  (Finset.univ.filter fun A : Fin n × Fin 5 → Fin 3 =>
    HardinA229691.defects HardinA229691.horizontal HardinA229691.antidiagonal
      (List.ofFn fun i j => A (i, j)) = 2 ∧
    @HardinA229691.Canonical (Fin n × Fin 5)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A).card

/-- OEIS A229691, the displayed recurrence at each index at least eight. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    (HardinA229691.count (n + 8) : ℤ) =
      45 * HardinA229691.count (n + 7) - 729 * HardinA229691.count (n + 6)
        + 4995 * HardinA229691.count (n + 5) - 13122 * HardinA229691.count (n + 4)
        + 14580 * HardinA229691.count (n + 3) - 5832 * HardinA229691.count (n + 2)
