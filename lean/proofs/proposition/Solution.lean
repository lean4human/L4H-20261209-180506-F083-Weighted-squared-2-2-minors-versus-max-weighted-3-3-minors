import Target

private theorem recoverPairMinor {n : ℕ} (x y z : Fin n → ℝ)
    (hz : ∑ k, z k ^ 2 = 1)
    (hx : ∑ k, z k * x k = 0)
    (hy : ∑ k, z k * y k = 0)
    (i j : Fin n) :
    (∑ k, z k * qMinor x y z i j k) = pMinor x y i j := by
  calc
    _ = ∑ k, (pMinor x y i j * z k ^ 2 +
        (y i * z j - y j * z i) * (z k * x k) +
        (x j * z i - x i * z j) * (z k * y k)) := by
      apply Finset.sum_congr rfl
      intro k _
      simp [qMinor, Matrix.det_fin_three, pMinor]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hz, hx, hy,
        mul_one, mul_zero, add_zero]

open scoped BigOperators

private noncomputable def contract3 {ι : Type} [Fintype ι] (z : ι → ℝ)
    (B : ι → ι → ι → ℝ) (i j : ι) : ℝ :=
  ∑ k, z k * B i j k

private def wedge3 {ι : Type} (z : ι → ℝ) (C : ι → ι → ℝ) (i j k : ι) : ℝ :=
  z i * C j k - z j * C i k + z k * C i j

private theorem cubeSwapFirst {ι : Type} [Fintype ι] (f : ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, f j i k) = ∑ i, ∑ j, ∑ k, f i j k := by
  exact Finset.sum_comm

private theorem cubeSwapLast {ι : Type} [Fintype ι] (f : ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, f i k j) = ∑ i, ∑ j, ∑ k, f i j k := by
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

private theorem wedgePairing {ι : Type} [Fintype ι] (z : ι → ℝ)
    (B : ι → ι → ι → ℝ) (C : ι → ι → ℝ)
    (hs : ∀ i j k, B j i k = -B i j k)
    (ht : ∀ i j k, B i k j = -B i j k) :
    (∑ i, ∑ j, ∑ k, B i j k * wedge3 z C i j k) =
      3 * ∑ i, ∑ j, contract3 z B i j * C i j := by
  let f (i j k : ι) := B i j k * (z k * C i j)
  have first :
      (∑ i, ∑ j, ∑ k, B i j k * (z i * C j k)) =
        ∑ i, ∑ j, ∑ k, f i j k := by
    calc
      _ = ∑ i, ∑ j, ∑ k, f j k i := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        dsimp [f]
        rw [ht j i k, hs i j k]
        ring
      _ = ∑ i, ∑ j, ∑ k, f i k j :=
        cubeSwapFirst (fun i j k => f i k j)
      _ = _ := cubeSwapLast f
  have middle :
      (∑ i, ∑ j, ∑ k, -(B i j k * (z j * C i k))) =
        ∑ i, ∑ j, ∑ k, f i j k := by
    calc
      _ = ∑ i, ∑ j, ∑ k, f i k j := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        dsimp [f]
        rw [ht i j k]
        ring
      _ = _ := cubeSwapLast f
  have last :
      (∑ i, ∑ j, ∑ k, f i j k) =
        ∑ i, ∑ j, contract3 z B i j * C i j := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [contract3, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [f]
    ring
  calc
    _ = ∑ i, ∑ j, ∑ k, (B i j k * (z i * C j k) +
        -(B i j k * (z j * C i k)) + f i j k) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      dsimp [f, wedge3]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, first, middle, last]
      ring


private theorem contract3_repeated {ι : Type} [Fintype ι] (z : ι → ℝ) (B : ι → ι → ι → ℝ)
    (ht : ∀ i j k, B i k j = -B i j k) (i : ι) :
    (∑ j, z j * contract3 z B i j) = 0 := by
  let F (j k : ι) := z j * (z k * B i j k)
  have hsum : (∑ j, z j * contract3 z B i j) = ∑ j, ∑ k, F j k := by
    simp [F, contract3, Finset.mul_sum]
  have hs (j k : ι) : F k j = -F j k := by
    simp only [F, ht i j k]
    ring
  have swap : (∑ j, ∑ k, F k j) = ∑ j, ∑ k, F j k := Finset.sum_comm
  rw [hsum]
  have negated : (∑ j, ∑ k, F k j) = -(∑ j, ∑ k, F j k) := by
    calc
      _ = ∑ j, ∑ k, -F j k :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hs j k
      _ = _ := by simp only [Finset.sum_neg_distrib]
  linarith

private theorem contract3_wedge3 {ι : Type} [Fintype ι] (z : ι → ℝ)
    (hz : ∑ k, z k ^ 2 = 1) (C : ι → ι → ℝ)
    (hc : ∀ i, (∑ k, z k * C i k) = 0) (i j : ι) :
    contract3 z (wedge3 z C) i j = C i j := by
  calc
    _ = ∑ k, (z i * (z k * C j k) + (-z j) * (z k * C i k) +
          C i j * z k ^ 2) := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [wedge3]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hz, hc, mul_one,
        mul_zero, zero_add]

private theorem alternatingContractionNorm {ι : Type} [Fintype ι] (z : ι → ℝ) (B : ι → ι → ι → ℝ)
    (hz : ∑ k, z k ^ 2 = 1)
    (hs : ∀ i j k, B j i k = -B i j k)
    (ht : ∀ i j k, B i k j = -B i j k) :
    3 * (∑ i, ∑ j, (contract3 z B i j) ^ 2) ≤ ∑ i, ∑ j, ∑ k, (B i j k) ^ 2 := by
  let C := contract3 z B
  let W := wedge3 z C
  have cSwap (i j : ι) : C j i = -C i j := by
    simp [C, contract3, hs i j, Finset.sum_neg_distrib]
  have wSwapFirst (i j k : ι) : W j i k = -W i j k := by
    simp only [W, wedge3, cSwap i j]
    ring
  have wSwapLast (i j k : ι) : W i k j = -W i j k := by
    simp only [W, wedge3, cSwap j k]
    ring
  have wRec (i j : ι) : contract3 z W i j = C i j :=
    contract3_wedge3 z hz C (contract3_repeated z B ht) i j
  have self :
      (∑ i, ∑ j, ∑ k, (W i j k) ^ 2) = 3 * ∑ i, ∑ j, (C i j) ^ 2 := by
    simpa only [pow_two, wRec] using wedgePairing z W C wSwapFirst wSwapLast
  have cross :
      (∑ i, ∑ j, ∑ k, B i j k * W i j k) = 3 * ∑ i, ∑ j, (C i j) ^ 2 := by
    simpa only [pow_two] using wedgePairing z B C hs ht
  have hnonneg : 0 ≤ ∑ i, ∑ j, ∑ k, (B i j k - W i j k) ^ 2 :=
    Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have expand :
      (∑ i, ∑ j, ∑ k, (B i j k - W i j k) ^ 2) =
        (∑ i, ∑ j, ∑ k, (B i j k) ^ 2) -
          2 * (∑ i, ∑ j, ∑ k, B i j k * W i j k) +
          ∑ i, ∑ j, ∑ k, (W i j k) ^ 2 := by
    calc
      _ = ∑ i, ∑ j, ∑ k, ((B i j k) ^ 2 - 2 * (B i j k * W i j k) + (W i j k) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [expand, self, cross] at hnonneg
  change 3 * (∑ i, ∑ j, (C i j) ^ 2) ≤ _
  linarith

private theorem qSwapFirst {n : ℕ} (x y z : Fin n → ℝ) (i j k : Fin n) :
    qMinor x y z j i k = -qMinor x y z i j k := by
  simp [qMinor, Matrix.det_fin_three]
  ring

private theorem qSwapLast {n : ℕ} (x y z : Fin n → ℝ) (i j k : Fin n) :
    qMinor x y z i k j = -qMinor x y z i j k := by
  simp [qMinor, Matrix.det_fin_three]
  ring

private theorem weightedMinorFamilyDense {n : ℕ} (x y z : Fin n → ℝ)
    (hz : ∑ k, z k ^ 2 = 1)
    (hx : ∑ k, z k * x k = 0)
    (hy : ∑ k, z k * y k = 0)
    (F : Fin n → Fin n → Prop) (sym : ∀ i j, F i j ↔ F j i) [DecidableRel F] :
    3 * (∑ i, ∑ j, if F i j then (pMinor x y i j) ^ 2 else 0) ≤
      ∑ i, ∑ j, ∑ k,
        if F i j ∨ F i k ∨ F j k then (qMinor x y z i j k) ^ 2 else 0 := by
  let B (i j k : Fin n) : ℝ := if F i j ∨ F i k ∨ F j k then qMinor x y z i j k else 0
  have hs (i j k : Fin n) : B j i k = -B i j k := by
    have equiv : (F j i ∨ F j k ∨ F i k) ↔ (F i j ∨ F i k ∨ F j k) := by
      rw [← sym i j]
      tauto
    unfold B
    by_cases h : F i j ∨ F i k ∨ F j k
    · simp [h, equiv.mpr h, qSwapFirst x y z i j k]
    · have h' := mt equiv.mp h
      simp [h, h']
  have ht (i j k : Fin n) : B i k j = -B i j k := by
    have equiv : (F i k ∨ F i j ∨ F k j) ↔ (F i j ∨ F i k ∨ F j k) := by
      rw [← sym j k]
      tauto
    unfold B
    by_cases h : F i j ∨ F i k ∨ F j k
    · simp [h, equiv.mpr h, qSwapLast x y z i j k]
    · have h' := mt equiv.mp h
      simp [h, h']
  have hcut (i j : Fin n) : (if F i j then (pMinor x y i j) ^ 2 else 0) ≤
        (contract3 z B i j) ^ 2 := by
    by_cases h : F i j
    · have hrec : contract3 z B i j = pMinor x y i j := by
        unfold contract3
        calc
          _ = ∑ k, z k * qMinor x y z i j k :=
            Finset.sum_congr rfl fun k _ => by simp [B, h]
          _ = _ := recoverPairMinor x y z hz hx hy i j
      simp [h, hrec]
    · simp [h, sq_nonneg]
  calc
    _ ≤ 3 * (∑ i, ∑ j, (contract3 z B i j) ^ 2) := by
      gcongr
      exact hcut i j
    _ ≤ ∑ i, ∑ j, ∑ k, (B i j k) ^ 2 := alternatingContractionNorm z B hz hs ht
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      unfold B
      split <;> simp


private theorem weightedMinorTotalDense {n : ℕ} (x y z : Fin n → ℝ)
    (hz : ∑ k, z k ^ 2 = 1)
    (hx : ∑ k, z k * x k = 0)
    (hy : ∑ k, z k * y k = 0) :
    (∑ i, ∑ j, ∑ k, (qMinor x y z i j k) ^ 2) =
      3 * ∑ i, ∑ j, (pMinor x y i j) ^ 2 := by
  have eqWedge (i j k : Fin n) :
      wedge3 z (pMinor x y) i j k = qMinor x y z i j k := by
    simp [wedge3, pMinor, qMinor, Matrix.det_fin_three]
    ring
  have hrec (i j : Fin n) : contract3 z (qMinor x y z) i j = pMinor x y i j :=
    recoverPairMinor x y z hz hx hy i j
  simpa only [eqWedge, hrec, pow_two] using
    wedgePairing z (qMinor x y z) (pMinor x y) (qSwapFirst x y z) (qSwapLast x y z)

open MeasureTheory Set

private theorem stepIntegrable (w c a b : ℝ) :
    IntervalIntegrable (fun t => if t ≤ w then c else 0) volume a b := by
  have hfun : (Iic w).indicator (fun _ : ℝ => c) =
      (fun t => if t ≤ w then c else 0) := by
    funext t
    by_cases h : t ≤ w
    · rw [indicator_of_mem (show t ∈ Iic w from h)]
      simp [h]
    · rw [indicator_of_notMem (show t ∉ Iic w from h)]
      simp [h]
  rw [← hfun, intervalIntegrable_iff]
  exact (intervalIntegrable_const (c := c) (a := a) (b := b)
    (μ := volume)).def'.indicator (t := Iic w) measurableSet_Iic

private theorem stepIntegral {w a b : ℝ} (h : w ∈ Icc a b) (c : ℝ) :
    (∫ t in a..b, if t ≤ w then c else 0) = (w - a) * c := by
  simpa [Set.indicator, intervalIntegral.integral_const, smul_eq_mul] using
    (intervalIntegral.integral_indicator (f := fun _ : ℝ => c) (μ := volume) h)

private theorem compareFiniteWeights {I J : Type} [Fintype I] [Fintype J]
    (f : I → ℝ) (g : J → ℝ) (x : I → ℝ) (y : J → ℝ)
    (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ i, |f i| ≤ M) (hg : ∀ j, |g j| ≤ M)
    (hmass : (∑ i, x i) = ∑ j, y j)
    (htail : ∀ t : ℝ, (∑ i, if t ≤ f i then x i else 0) ≤
        ∑ j, if t ≤ g j then y j else 0) :
    (∑ i, f i * x i) ≤ ∑ j, g j * y j := by
  have L :
      (∫ t in -M..M, ∑ i, if t ≤ f i then x i else 0) =
        ∑ i, (f i + M) * x i := by
    rw [intervalIntegral.integral_finsetSum (fun i _ => stepIntegrable (f i) (x i) (-M) M)]
    exact Finset.sum_congr rfl fun i _ => by
      simpa only [sub_neg_eq_add] using stepIntegral (abs_le.mp (hf i)) (x i)
  have R :
      (∫ t in -M..M, ∑ j, if t ≤ g j then y j else 0) =
        ∑ j, (g j + M) * y j := by
    rw [intervalIntegral.integral_finsetSum (fun j _ => stepIntegrable (g j) (y j) (-M) M)]
    exact Finset.sum_congr rfl fun j _ => by
      simpa only [sub_neg_eq_add] using stepIntegral (abs_le.mp (hg j)) (y j)
  have monotone := intervalIntegral.integral_mono_on (by linarith : -M ≤ M)
    (IntervalIntegrable.sum Finset.univ fun i _ => stepIntegrable (f i) (x i) (-M) M)
    (IntervalIntegrable.sum Finset.univ fun j _ => stepIntegrable (g j) (y j) (-M) M)
    (fun t _ => by simpa only [Finset.sum_apply] using htail t)
  simp only [Finset.sum_apply] at monotone
  rw [L, R] at monotone
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hmass] at monotone
  linarith

private theorem denseWeightedMinors {n : ℕ} (x y z : Fin n → ℝ)
    (hz : ∑ k, z k ^ 2 = 1)
    (hx : ∑ k, z k * x k = 0)
    (hy : ∑ k, z k * y k = 0)
    (a : Fin n → Fin n → ℝ) (ha : ∀ i j, a i j = a j i) :
    3 * (∑ i, ∑ j, a i j * (pMinor x y i j) ^ 2) ≤
      ∑ i, ∑ j, ∑ k, max (max (a i j) (a i k)) (a j k) * (qMinor x y z i j k) ^ 2 := by
  let aw (p : Fin n × Fin n) := a p.1 p.2
  let bw (p : Fin n × Fin n × Fin n) := max (max (a p.1 p.2.1) (a p.1 p.2.2))
    (a p.2.1 p.2.2)
  let pm (p : Fin n × Fin n) := 3 * (pMinor x y p.1 p.2) ^ 2
  let qm (p : Fin n × Fin n × Fin n) := (qMinor x y z p.1 p.2.1 p.2.2) ^ 2
  let M := (∑ p, |aw p|) + ∑ p, |bw p|
  have hM : 0 ≤ M := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hL (p : Fin n × Fin n) : |aw p| ≤ M :=
    le_trans (Finset.single_le_sum (fun i _ => abs_nonneg (aw i)) (Finset.mem_univ p))
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hR (p : Fin n × Fin n × Fin n) : |bw p| ≤ M :=
    le_trans (Finset.single_le_sum (fun i _ => abs_nonneg (bw i)) (Finset.mem_univ p))
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hmass : (∑ p, pm p) = ∑ p, qm p := by
    simpa only [pm, qm, Fintype.sum_prod_type, Finset.mul_sum] using
      (weightedMinorTotalDense x y z hz hx hy).symm
  have htail (t : ℝ) : (∑ p, if t ≤ aw p then pm p else 0) ≤
      ∑ p, if t ≤ bw p then qm p else 0 := by
    have h := weightedMinorFamilyDense x y z hz hx hy (fun i j => t ≤ a i j)
      (fun i j => by rw [ha i j])
    simpa only [aw, bw, pm, qm, Fintype.sum_prod_type, Finset.mul_sum, le_max_iff,
      or_assoc, mul_ite, mul_zero] using h
  have result := compareFiniteWeights aw bw pm qm M hM hL hR hmass htail
  simpa only [aw, bw, pm, qm, Fintype.sum_prod_type, Finset.mul_sum,
    mul_left_comm] using result

private theorem cubeSwap01 {ι : Type} [Fintype ι] (f : ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, f j i k) = ∑ i, ∑ j, ∑ k, f i j k := Finset.sum_comm

private theorem cubeSwap12 {ι : Type} [Fintype ι] (f : ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, f i k j) = ∑ i, ∑ j, ∑ k, f i j k :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem orderedPairs {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hs : ∀ i j, f j i = f i j) (hz : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = 2 * ∑ i, ∑ j, if i < j then f i j else 0 := by
  let ordered (i j : Fin n) := if i < j then f i j else 0
  have pointwise (i j : Fin n) : f i j = ordered i j + ordered j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [ordered, h, not_lt_of_ge h.le]
    · simp [ordered, hz]
    · simp [ordered, h, not_lt_of_ge h.le, hs j i]
  calc
    _ = ∑ i, ∑ j, (ordered i j + ordered j i) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => pointwise i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, two_mul]
      rw [show (∑ i, ∑ j, ordered j i) = (∑ i, ∑ j, ordered i j) from Finset.sum_comm]

private theorem orderedTriples {n : ℕ} (f : Fin n → Fin n → Fin n → ℝ)
    (hs : ∀ i j k, f j i k = f i j k)
    (ht : ∀ i j k, f i k j = f i j k)
    (hz : ∀ i j k, (i = j ∨ i = k ∨ j = k) → f i j k = 0) :
    (∑ i, ∑ j, ∑ k, f i j k) =
      6 * ∑ i, ∑ j, ∑ k, if i < j ∧ j < k then f i j k else 0 := by
  let ordered (i j k : Fin n) := if i < j ∧ j < k then f i j k else 0
  have pointwise (i j k : Fin n) : f i j k =
      ordered i j k + ordered i k j + ordered j i k + ordered j k i +
        ordered k i j + ordered k j i := by
    have h1 : f i k j = f i j k := ht i j k
    have h2 : f j i k = f i j k := hs i j k
    have h3 : f j k i = f i j k := (ht j i k).trans h2
    have h4 : f k i j = f i j k := (hs i k j).trans h1
    have h5 : f k j i = f i j k := (hs j k i).trans h3
    dsimp only [ordered]
    split_ifs <;> try omega
    all_goals try simp only [h1, h2, h3, h4, h5, add_zero, zero_add]
    all_goals
      have hd : i = j ∨ i = k ∨ j = k := by omega
      exact hz i j k hd
  let total := ∑ i, ∑ j, ∑ k, ordered i j k
  have h1 : (∑ i, ∑ j, ∑ k, ordered i k j) = total := cubeSwap12 ordered
  have h2 : (∑ i, ∑ j, ∑ k, ordered j i k) = total := cubeSwap01 ordered
  have h3 : (∑ i, ∑ j, ∑ k, ordered j k i) = total :=
    (cubeSwap01 (fun i j k => ordered i k j)).trans h1
  have h4 : (∑ i, ∑ j, ∑ k, ordered k i j) = total :=
    (cubeSwap12 (fun i j k => ordered j i k)).trans h2
  have h5 : (∑ i, ∑ j, ∑ k, ordered k j i) = total :=
    (cubeSwap01 (fun i j k => ordered k i j)).trans h4
  calc
    _ = ∑ i, ∑ j, ∑ k, (ordered i j k + ordered i k j + ordered j i k +
        ordered j k i + ordered k i j + ordered k j i) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => pointwise i j k
    _ = _ := by
      simp only [Finset.sum_add_distrib, h1, h2, h3, h4, h5]
      change total + total + total + total + total + total = 6 * total
      ring

theorem wishpool_solution : wishpool_target_prop := by
  intro n _ x y z hz hx hy a ha
  have ha' (i j : Fin n) : a i j = a j i := by
    by_cases h : i = j
    · rw [h]
    · exact ha i j h
  let pairs (i j : Fin n) := a i j * (pMinor x y i j) ^ 2
  let triples (i j k : Fin n) := max (max (a i j) (a i k)) (a j k) * (qMinor x y z i j k) ^ 2
  have hpair := orderedPairs pairs (fun i j => by
    have hp : pMinor x y j i = -pMinor x y i j := by simp [pMinor]
    simp only [pairs, ha' j i, hp, even_two, Even.neg_pow]) (fun i => by simp [pairs, pMinor])
  have htrip := orderedTriples triples (fun i j k => by
    have hm : max (max (a j i) (a j k)) (a i k) =
        max (max (a i j) (a i k)) (a j k) := by
      rw [ha' j i]
      exact max_right_comm _ _ _
    simp only [triples, hm, qSwapFirst x y z i j k, even_two, Even.neg_pow])
    (fun i j k => by
      have hm : max (max (a i k) (a i j)) (a k j) =
          max (max (a i j) (a i k)) (a j k) := by
        rw [ha' k j, max_comm (a i k) (a i j)]
      simp only [triples, hm, qSwapLast x y z i j k, even_two, Even.neg_pow])
    (fun i j k repeated => by
      have qFirst (u v : Fin n) : qMinor x y z u u v = 0 := by
        linarith [qSwapFirst x y z u u v]
      have qLast (u v : Fin n) : qMinor x y z u v v = 0 := by
        linarith [qSwapLast x y z u v v]
      have qOuter (u v : Fin n) : qMinor x y z u v u = 0 := by
        simpa [qFirst u v] using qSwapLast x y z u u v
      rcases repeated with h | h | h
      · subst j
        simp [triples, qFirst]
      · subst k
        simp [triples, qOuter]
      · subst k
        simp [triples, qLast])
  have bound := denseWeightedMinors x y z hz hx hy a ha'
  change 3 * (∑ i, ∑ j, pairs i j) ≤ ∑ i, ∑ j, ∑ k, triples i j k at bound
  rw [hpair, htrip] at bound
  change (∑ i, ∑ j, if i < j then pairs i j else 0) ≤
    ∑ i, ∑ j, ∑ k, if i < j ∧ j < k then triples i j k else 0
  linarith only [bound]
