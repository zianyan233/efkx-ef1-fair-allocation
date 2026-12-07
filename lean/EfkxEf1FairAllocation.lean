import Mathlib

/-! Algebraic certificates for the threshold and cardinality arguments.
The order lemmas use a real parameter k so they specialize to every integer k ≥ 2.
The finite numerical certificates use rational arithmetic. -/
namespace EfkxEf1FairAllocation

noncomputable def thetaStar (k : ℝ) : ℝ := (k + Real.sqrt (k^2 + 4)) / 2
noncomputable def lambdaStar (k : ℝ) : ℝ := thetaStar k - k + 1
noncomputable def gammaStar (k : ℝ) : ℝ := (1 + Real.sqrt (4*k^2 + 1)) / (2*k)

noncomputable def draftFactor (k θ l : ℝ) : ℝ :=
  min (min (1/l) (θ/(θ+1))) (min ((l+k-1)/(l+k)) ((k+1)/(k+2)))

theorem theta_root {k : ℝ} (hk : 2 ≤ k) :
    (thetaStar k)^2 - k * thetaStar k = 1 ∧
    k < thetaStar k ∧ thetaStar k < k+1 := by
  have hs := Real.sq_sqrt (show 0 ≤ k^2 + 4 by positivity)
  have hn := Real.sqrt_nonneg (k^2 + 4)
  unfold thetaStar
  constructor
  · nlinarith
  constructor
  · nlinarith [sq_nonneg (Real.sqrt (k^2 + 4) - k),
      Real.lt_sqrt_of_sq_lt (show k^2 < k^2+4 by linarith)]
  · have h := (Real.sqrt_lt' (show 0 < k+2 by linarith)).2
          (show k^2+4 < (k+2)^2 by nlinarith)
    linarith

theorem draft_crossing_iff {k l : ℝ} (hk : 2 ≤ k) (hl : 1 < l) :
    1/l = (l+k-1)/(l+k) ↔ l^2+(k-2)*l-k = 0 := by
  rw [div_eq_div_iff (by linarith : l ≠ 0) (by linarith : l+k ≠ 0)]
  constructor <;> intro h <;> nlinarith

theorem draft_crossing {k : ℝ} (hk : 2 ≤ k) :
    1 < lambdaStar k ∧ lambdaStar k < 2 ∧
    lambdaStar k = 1 + 1/thetaStar k ∧
    1/lambdaStar k = thetaStar k/(thetaStar k+1) ∧
    1/lambdaStar k = (lambdaStar k+k-1)/(lambdaStar k+k) ∧
    1/lambdaStar k = (k+Real.sqrt (k^2+4)-2)/(2*k) := by
  obtain ⟨hr, ht, hu⟩ := theta_root hk
  have ht0 : 0 < thetaStar k := by linarith
  have hp : lambdaStar k * thetaStar k = thetaStar k+1 := by
    unfold lambdaStar
    nlinarith
  have hl : 1 < lambdaStar k := by unfold lambdaStar; linarith
  have hlt : lambdaStar k < 2 := by unfold lambdaStar; linarith
  have he : 1/lambdaStar k = thetaStar k/(thetaStar k+1) := by
    apply (div_eq_div_iff (by linarith) (by linarith)).2
    nlinarith
  refine ⟨hl, hlt, ?_, he, ?_, ?_⟩
  · field_simp
    nlinarith
  · convert he using 2 <;> unfold lambdaStar <;> ring
  · rw [he]
    have h : thetaStar k/(thetaStar k+1) = (thetaStar k-1)/k := by
      apply (div_eq_div_iff (by linarith) (by linarith)).2
      nlinarith
    rw [h]
    unfold thetaStar
    ring

theorem draft_optimal_value {k θ : ℝ} (hk : 2 ≤ k) (hθ : thetaStar k ≤ θ) :
    draftFactor k θ (lambdaStar k) = 1/lambdaStar k := by
  obtain ⟨_, ht, hu⟩ := theta_root hk
  obtain ⟨_, _, _, he, hf, _⟩ := draft_crossing hk
  have ha : 1/lambdaStar k ≤ θ/(θ+1) := by
    rw [he, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hb : 1/lambdaStar k ≤ (k+1)/(k+2) := by
    rw [he, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  simp only [draftFactor, ← hf, min_eq_left ha, min_eq_left hb, min_self]

theorem draft_upper_bound {k θ l : ℝ} (hk : 2 ≤ k) (hl : 1 < l) :
    draftFactor k θ l ≤ 1/lambdaStar k := by
  obtain ⟨hs, _, _, _, he, _⟩ := draft_crossing hk
  by_cases h : lambdaStar k ≤ l
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans
      (one_div_le_one_div_of_le (by linarith) h))
  · apply (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    rw [he, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [lt_of_not_ge h]

theorem penalty_crossing_iff {k g : ℝ} (hg : 0 < g) (hd : 0 < k-(k-1)*g) :
    k*(g-1)/(k-(k-1)*g) = 1/g ↔ k*g^2-g-k = 0 := by
  rw [div_eq_div_iff (ne_of_gt hd) (ne_of_gt hg)]
  constructor <;> intro h <;> nlinarith

theorem gamma_root {k : ℝ} (hk : 2 ≤ k) :
    k*(gammaStar k)^2-gammaStar k-k = 0 ∧
    1 < gammaStar k ∧ gammaStar k < 1+1/k := by
  have hk0 : 0 < k := by linarith
  have hs := Real.sq_sqrt (show 0 ≤ 4*k^2+1 by positivity)
  have hlo := Real.lt_sqrt_of_sq_lt (show (2*k)^2 < 4*k^2+1 by nlinarith)
  have hup := (Real.sqrt_lt' (show 0 < 2*k+1 by linarith)).2
          (show 4*k^2+1 < (2*k+1)^2 by nlinarith)
  unfold gammaStar
  constructor
  · field_simp
    rw [mul_comm (k^2) 4]
    nlinarith
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · field_simp
    linarith

theorem penalty_crossing {k : ℝ} (hk : 2 ≤ k) :
    k*(gammaStar k-1)/(k-(k-1)*gammaStar k) = 1/gammaStar k := by
  obtain ⟨hr, hg, hu⟩ := gamma_root hk
  have hu' : (gammaStar k-1)*k < 1 := (lt_div_iff₀ (by linarith)).1 (by linarith)
  apply (penalty_crossing_iff (by linarith) (by nlinarith)).2 hr

theorem kernel_algebra {k : ℝ} (hk : 2 ≤ k) :
    gammaStar k/(gammaStar k-1) = k*(gammaStar k+1) ∧
    2*k < k*(gammaStar k+1) ∧ k*(gammaStar k+1) < 2*k+1 := by
  obtain ⟨hr, hg, hu⟩ := gamma_root hk
  have hu' : (gammaStar k-1)*k < 1 := (lt_div_iff₀ (by linarith)).1 (by linarith)
  refine ⟨(div_eq_iff (by linarith)).2 (by nlinarith), ?_, by nlinarith⟩
  nlinarith [mul_pos (show 0 < k by linarith) (sub_pos.mpr hg)]

theorem marginal_cutoff {k : ℝ} (hk : 2 ≤ k) :
    2*k-1 < 1/(gammaStar k-1) ∧ 1/(gammaStar k-1) < 2*k := by
  obtain ⟨_, hg, _⟩ := gamma_root hk
  obtain ⟨he, hlo, hhi⟩ := kernel_algebra hk
  have h : 1/(gammaStar k-1) = gammaStar k/(gammaStar k-1)-1 := by
    field_simp [show gammaStar k-1 ≠ 0 by linarith]
    ring
  rw [h, he]
  constructor <;> linarith

theorem bundle_cap {k s : ℕ} (hk : 2 ≤ k)
    (hdrop : (s : ℝ) * (1-1/gammaStar k) ≤ 1) : s ≤ 2*k := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨_, hg, _⟩ := gamma_root hk'
  obtain ⟨he, _, hu⟩ := kernel_algebra hk'
  have hs : (s : ℝ) ≤ gammaStar k/(gammaStar k-1) := by
    apply (le_div_iff₀ (by linarith)).2
    have h := mul_le_mul_of_nonneg_right hdrop (show 0 ≤ gammaStar k by linarith)
    field_simp at h
    linarith
  rw [he] at hs
  have hl : s < 2*k+1 := by exact_mod_cast (lt_of_le_of_lt hs hu)
  omega

theorem assigned_and_union_bounds {n k : ℕ} (size listSize : Fin n → ℕ)
    (h : ∀ i, size i ≤ 2*k) (hr : ∀ i, listSize i ≤ 2*k*n) :
    ∑ i, size i ≤ 2*k*n ∧ ∑ i, listSize i ≤ 2*k*n*n := by
  constructor
  · simpa [Nat.mul_comm] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
  · simpa [Nat.mul_comm] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hr i)

/-- If an occupied good lies below a full top list, some listed good is free. -/
theorem free_listed_good {α : Type*} [DecidableEq α] (top used : Finset α)
    (hs : used.card ≤ top.card) {g : α} (hg : g ∈ used) (hout : g ∉ top) :
    ∃ h ∈ top, h ∉ used := by
  by_contra! hall
  have hsub : insert g top ⊆ used := Finset.insert_subset hg hall
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hout] at hcard
  omega

theorem penalty_branch_order {k g : ℝ} (hk : 2 ≤ k) (hg : 1 < g)
    (hd : 0 < k-(k-1)*g) :
    k*(g-1)/(k-(k-1)*g) ≤ 1/g ↔ g ≤ gammaStar k := by
  obtain ⟨hr, hs, _⟩ := gamma_root hk
  have hpos : 0 < k*(g+gammaStar k)-1 := by
    nlinarith [mul_nonneg (show 0 ≤ k-2 by linarith)
      (show 0 ≤ g+gammaStar k by linarith)]
  rw [div_le_div_iff₀ hd (by linarith)]
  constructor
  · intro h
    by_contra! hb
    nlinarith [mul_pos (sub_pos.mpr hb) hpos]
  · intro h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hpos.le]

theorem penalty_factor_test {k r : ℝ} (hk : 2 ≤ k) (hr : 0 ≤ r) :
    1/gammaStar k < r ↔ 0 < k*r^2+r-k := by
  obtain ⟨hroot, hg, _⟩ := gamma_root hk
  have hg0 : 0 < gammaStar k := by linarith
  have he : k*(1/gammaStar k)^2+1/gammaStar k-k = 0 := by
    field_simp
    nlinarith
  have hp : 0 < k*(r + 1/gammaStar k)+1 := by positivity
  have hid : k*r^2+r-k = (r-1/gammaStar k)*(k*(r+1/gammaStar k)+1) := by
    nlinarith
  rw [hid, mul_pos_iff_of_pos_right hp, sub_pos]

theorem finite_factor_bounds :
    1/gammaStar 2 < 10000/12807 ∧ 1/gammaStar 3 < 2500/2951 ∧
    1/gammaStar 2 < 100/127 := by
  constructor
  · apply (penalty_factor_test (by norm_num) (by norm_num)).2
    norm_num
  constructor <;> apply (penalty_factor_test (by norm_num) (by norm_num)).2 <;> norm_num

theorem integer_certificate :
    (100/127 : ℚ) < 4/5 ∧ (227/100 : ℚ)*(22/50) = 2497/2500 ∧
    (2497/2500 : ℚ) < 1 := by norm_num

-- At a positive ratio r, k*r²+r-k > 0 means r is above the penalized guarantee.
theorem finite_penalty_certificates :
    let above := fun (k r : ℚ) => 0 < k*r^2+r-k
    above 2 (10000/12807) ∧ (10000/12807 : ℚ) < 10970000/14028903 ∧
    (10970000/14028903 : ℚ) < 100/127 ∧
    above 3 (2500/2951) ∧ (2500/2951 : ℚ) < 45910000/54085409 ∧
    (45910000/54085409 : ℚ) < 17/20 := by norm_num

theorem finite_draft_certificates :
    (2/3 : ℚ) < 2001/3001 ∧ (9/13 : ℚ) < 2251/3251 ∧
    (3/4 : ℚ) < 3001/4001 ∧ (13/17 : ℚ) < 3251/4251 ∧
    draftFactor 2 2 (5/4) = 2/3 ∧ draftFactor 3 4 (5/4) = 13/17 := by
  norm_num [draftFactor, min_def]

#print axioms theta_root
#print axioms draft_crossing_iff
#print axioms draft_crossing
#print axioms draft_optimal_value
#print axioms draft_upper_bound
#print axioms penalty_crossing_iff
#print axioms gamma_root
#print axioms penalty_crossing
#print axioms kernel_algebra
#print axioms marginal_cutoff
#print axioms bundle_cap
#print axioms assigned_and_union_bounds
#print axioms free_listed_good
#print axioms penalty_branch_order
#print axioms penalty_factor_test
#print axioms finite_factor_bounds
#print axioms integer_certificate
#print axioms finite_penalty_certificates
#print axioms finite_draft_certificates

end EfkxEf1FairAllocation
