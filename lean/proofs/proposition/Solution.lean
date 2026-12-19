import Target

open MeasureTheory Filter Set

private lemma cosh_eq_one_add_two_sinh_half_sq (t : ℝ) :
    Real.cosh t = 1 + 2 * Real.sinh (t / 2) ^ 2 := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have h1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-t) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith

private lemma exp_neg_cosh_mul_cosh_half_le (u x : ℝ) (hu : 0 < u) (hx : 0 ≤ x) :
    Real.exp (-u * Real.cosh x) * Real.cosh (x / 2) ≤ (8 / u ^ 2) * Real.exp (-x) := by
  set t : ℝ := Real.exp (x / 2)
  have ht1 : 1 ≤ t := Real.one_le_exp (by linarith)
  have htpos : 0 < t := by linarith
  have htsq : t ^ 2 = Real.exp x := by
    dsimp [t]; rw [sq, ← Real.exp_add]; ring_nf
  have htinv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
  have hcosh_half : Real.cosh (x / 2) ≤ t := by
    rw [Real.cosh_eq, Real.exp_neg]
    linarith
  have hcosh_x : t ^ 2 / 2 ≤ Real.cosh x := by
    rw [Real.cosh_eq, htsq]
    have hneg : 0 ≤ Real.exp (-x) := le_of_lt (Real.exp_pos _)
    linarith
  have hy : 0 ≤ (u / 2) * t ^ 2 := by positivity
  have hexp_lb : ((u / 2) * t ^ 2) ^ 2 / 2 ≤ Real.exp ((u / 2) * t ^ 2) := by
    have h3 := Real.sum_le_exp_of_nonneg hy 3
    simp [Finset.sum_range_succ, Nat.factorial] at h3
    nlinarith
  have hmon : (u / 2) * t ^ 2 ≤ u * Real.cosh x := by nlinarith
  have hexp_ub : Real.exp (-u * Real.cosh x) ≤ (Real.exp ((u / 2) * t ^ 2))⁻¹ := by
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hden_pos : 0 < ((u / 2) * t ^ 2) ^ 2 / 2 := by positivity
  have hinv_le : (Real.exp ((u / 2) * t ^ 2))⁻¹ ≤ (((u / 2) * t ^ 2) ^ 2 / 2)⁻¹ :=
    inv_anti₀ hden_pos hexp_lb
  have hbound : Real.exp (-u * Real.cosh x) * Real.cosh (x / 2) ≤
      (((u / 2) * t ^ 2) ^ 2 / 2)⁻¹ * t := by
    have h1 : Real.exp (-u * Real.cosh x) ≤ (((u / 2) * t ^ 2) ^ 2 / 2)⁻¹ :=
      le_trans hexp_ub hinv_le
    have h2 : 0 ≤ Real.cosh (x / 2) := le_of_lt (Real.cosh_pos _)
    have h3 : 0 ≤ (((u / 2) * t ^ 2) ^ 2 / 2)⁻¹ := by positivity
    exact mul_le_mul h1 hcosh_half h2 h3
  have hexp_neg_x : Real.exp (-x) = (t ^ 2)⁻¹ := by
    rw [Real.exp_neg, htsq]
  rw [hexp_neg_x]
  refine le_trans hbound ?_
  have hu0 : u ≠ 0 := ne_of_gt hu
  have ht0 : t ≠ 0 := ne_of_gt htpos
  have hsimp : (((u / 2) * t ^ 2) ^ 2 / 2)⁻¹ * t = (8 / u ^ 2) * (t ^ 3)⁻¹ := by
    field_simp [hu0, ht0]
    ring
  rw [hsimp]
  have ht23 : t ^ 2 ≤ t ^ 3 := by nlinarith
  have hinv23 : (t ^ 3)⁻¹ ≤ (t ^ 2)⁻¹ := inv_anti₀ (by positivity) ht23
  exact mul_le_mul_of_nonneg_left hinv23 (by positivity)

private lemma besselK_half_eq (u : ℝ) (hu : 0 < u) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-u * Real.cosh t) * Real.cosh ((1 / 2 : ℝ) * t)) =
      Real.sqrt (Real.pi / (2 * u)) * Real.exp (-u) := by
  have hrew : ∀ t : ℝ, Real.exp (-u * Real.cosh t) * Real.cosh ((1 / 2 : ℝ) * t) =
      (2 * Real.exp (-u)) *
        (Real.exp (-(2 * u) * Real.sinh (t / 2) ^ 2) * ((1 / 2 : ℝ) * Real.cosh (t / 2))) := by
    intro t
    have hc : Real.cosh t = 1 + 2 * Real.sinh (t / 2) ^ 2 := cosh_eq_one_add_two_sinh_half_sq t
    have hhalf : (1 / 2 : ℝ) * t = t / 2 := by ring
    rw [hc, hhalf]
    have hexp : Real.exp (-u * (1 + 2 * Real.sinh (t / 2) ^ 2)) =
        Real.exp (-u) * Real.exp (-(2 * u) * Real.sinh (t / 2) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  simp_rw [hrew]
  rw [integral_const_mul]
  let f : ℝ → ℝ := fun x => Real.sinh (x / 2)
  let f' : ℝ → ℝ := fun x => (1 / 2 : ℝ) * Real.cosh (x / 2)
  let g : ℝ → ℝ := fun s => Real.exp (-(2 * u) * s ^ 2)
  have hf_cont : ContinuousOn f (Ici (0 : ℝ)) :=
    (Real.continuous_sinh.comp (continuous_id.div_const 2)).continuousOn
  have hf_tend : Tendsto f atTop atTop := by
    have hdiv : Tendsto (fun x : ℝ => x / 2) atTop atTop :=
      Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) tendsto_id
    have hsinh : Tendsto Real.sinh atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨max 0 (Real.log (2 * max b 0 + 1)), fun x hx => ?_⟩
      have hx0 : 0 ≤ x := le_trans (le_max_left _ _) hx
      have hx1 : Real.log (2 * max b 0 + 1) ≤ x := le_trans (le_max_right _ _) hx
      have hpos : 0 < 2 * max b 0 + 1 := by positivity
      have hexp : 2 * max b 0 + 1 ≤ Real.exp x := by
        simpa [Real.exp_log hpos] using Real.exp_le_exp.mpr hx1
      have hneg : Real.exp (-x) ≤ 1 := by
        simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hx0)
      rw [Real.sinh_eq]
      have hb : b ≤ max b 0 := le_max_left _ _
      linarith
    exact hsinh.comp hdiv
  have hf_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' x) (Ioi x) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2 : ℝ) x := by
      simpa using (hasDerivAt_id x).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ => Real.sinh (y / 2)) (Real.cosh (x / 2) * (1 / 2 : ℝ)) x :=
      HasDerivAt.sinh h1
    simpa [f, f', mul_comm] using h2.hasDerivWithinAt
  have hg_cont : ContinuousOn g (f '' Ioi (0 : ℝ)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn
  have hg_int : IntegrableOn g (f '' Ici (0 : ℝ)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 2 * u)).integrableOn
  have hcomp_int : IntegrableOn (fun x => (g ∘ f) x * f' x) (Ici (0 : ℝ)) volume := by
    have hdom_int : IntegrableOn (fun x : ℝ => (4 / (u ^ 2 * Real.exp (-u))) * Real.exp (-x)) (Ici (0 : ℝ)) volume := by
      have hexp_int : IntegrableOn (fun x : ℝ => Real.exp ((-1 : ℝ) * x)) (Ioi (0 : ℝ)) volume :=
        integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
      have hexp_ici : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ici (0 : ℝ)) volume := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        simpa using hexp_int
      exact hexp_ici.const_mul _
    refine hdom_int.mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul
        ((Real.continuous_sinh.comp (continuous_id.div_const 2)).pow 2))).mul
        (continuous_const.mul (Real.continuous_cosh.comp (continuous_id.div_const 2)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      have hnn : 0 ≤ (g ∘ f) x * f' x := by
        dsimp [g, f, f']
        have h1 : 0 ≤ Real.exp (-(2 * u) * Real.sinh (x / 2) ^ 2) := le_of_lt (Real.exp_pos _)
        have h2 : 0 ≤ (1 / 2 : ℝ) * Real.cosh (x / 2) := by
          have := Real.cosh_pos (x / 2); positivity
        exact mul_nonneg h1 h2
      rw [Real.norm_of_nonneg hnn]
      have hbound := exp_neg_cosh_mul_cosh_half_le u x hu hx
      have hrew_x := hrew x
      have hhalf : (1 / 2 : ℝ) * x = x / 2 := by ring
      rw [hhalf] at hrew_x
      have hepos : 0 < 2 * Real.exp (-u) := by positivity
      have hmul : (2 * Real.exp (-u)) * ((g ∘ f) x * f' x) ≤ (8 / u ^ 2) * Real.exp (-x) := by
        show (2 * Real.exp (-u)) * (Real.exp (-(2 * u) * Real.sinh (x / 2) ^ 2) * ((1 / 2 : ℝ) * Real.cosh (x / 2))) ≤ (8 / u ^ 2) * Real.exp (-x)
        rw [← hrew_x]; exact hbound
      have he0 : Real.exp (-u) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hu0 : u ≠ 0 := ne_of_gt hu
      have hrew_rhs : (4 / (u ^ 2 * Real.exp (-u))) * Real.exp (-x) =
          ((8 / u ^ 2) * Real.exp (-x)) / (2 * Real.exp (-u)) := by
        field_simp [he0, hu0]; ring
      rw [hrew_rhs]
      exact (le_div_iff₀' hepos).mpr hmul
  have hsub : ∫ x in Ioi (0 : ℝ), (g ∘ f) x * f' x = ∫ s in Ioi (f 0), g s :=
    integral_comp_mul_deriv_Ioi hf_cont hf_tend hf_deriv hg_cont hg_int hcomp_int
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hsub
  have hgauss : (∫ s in Ioi (0 : ℝ), g s) = Real.sqrt (Real.pi / (2 * u)) / 2 := by
    simpa [g, neg_mul] using integral_gaussian_Ioi (2 * u)
  have hsub' : (∫ a in Ioi (0 : ℝ), Real.exp (-(2 * u) * Real.sinh (a / 2) ^ 2) * ((1 / 2 : ℝ) * Real.cosh (a / 2))) =
      Real.sqrt (Real.pi / (2 * u)) / 2 := by
    simpa [g, f, f'] using hsub.trans hgauss
  rw [hsub']
  ring

private lemma hasDerivAt_besselK_half (u : ℝ) (hu : 0 < u) :
    HasDerivAt
      (fun x : ℝ => ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.cosh ((1 / 2 : ℝ) * t))
      (-Real.sqrt (Real.pi / 2) * ((2 * u + 1) / (2 * u * Real.sqrt u)) * Real.exp (-u)) u := by
  have heq : (fun x : ℝ => ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.cosh ((1 / 2 : ℝ) * t))
      =ᶠ[nhds u] (fun x : ℝ => Real.sqrt (Real.pi / 2) * ((Real.sqrt x)⁻¹ * Real.exp (-x))) := by
    filter_upwards [eventually_gt_nhds hu] with x hx
    rw [besselK_half_eq x hx]
    have hpi : Real.sqrt (Real.pi / (2 * x)) = Real.sqrt (Real.pi / 2) * (Real.sqrt x)⁻¹ := by
      rw [show Real.pi / (2 * x) = (Real.pi / 2) / x by ring,
          Real.sqrt_div (by positivity : (0 : ℝ) ≤ Real.pi / 2), div_eq_mul_inv]
    rw [hpi]; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u :=
    Real.hasDerivAt_sqrt (ne_of_gt hu)
  have hinv : HasDerivAt (fun x : ℝ => (Real.sqrt x)⁻¹)
      (-(1 / (2 * Real.sqrt u)) / (Real.sqrt u) ^ 2) u :=
    hsqrt.inv (ne_of_gt (Real.sqrt_pos.mpr hu))
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
    simpa using (hasDerivAt_neg u).exp
  have hprod := (hinv.mul hexp).const_mul (Real.sqrt (Real.pi / 2))
  convert hprod using 1
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt (le_of_lt hu)
  have hsu : Real.sqrt u ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu)
  have hu0 : u ≠ 0 := ne_of_gt hu
  field_simp [hsu, hu0]
  rw [hsq]
  ring

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hanti := h (1 / 2 : ℝ) (by norm_num)
  have h1_mem : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
  have h2_mem : (16 / 9 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
  have hlt : (1 : ℝ) < 16 / 9 := by norm_num
  have hgt := hanti h1_mem h2_mem hlt
  have hd1 := (hasDerivAt_besselK_half 1 (by norm_num)).deriv
  have hd2 := (hasDerivAt_besselK_half (16 / 9) (by norm_num)).deriv
  dsimp only at hgt
  rw [hd1, hd2] at hgt
  have hsq1 : Real.sqrt (1 : ℝ) = 1 := Real.sqrt_one
  have hsq2 : Real.sqrt (16 / 9 : ℝ) = 4 / 3 := by
    rw [show (16 / 9 : ℝ) = (4 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq1, hsq2] at hgt
  have hc : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
  have hsum : (164 / 81 : ℝ) < Real.exp (7 / 9 : ℝ) := by
    have h4 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 9) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h4
    linarith
  have hexp_pos : 0 < Real.exp (-(16 / 9 : ℝ)) := Real.exp_pos _
  have hpos : 0 < Real.sqrt (Real.pi / 2) * Real.exp (-(16 / 9 : ℝ)) := mul_pos hc hexp_pos
  have hexp_rel : Real.exp (-(1 : ℝ)) = Real.exp (7 / 9 : ℝ) * Real.exp (-(16 / 9 : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_rel] at hgt
  have hgt' : -(82 / 27 : ℝ) * (Real.sqrt (Real.pi / 2) * Real.exp (-(16 / 9 : ℝ))) <
      -(3 / 2 : ℝ) * Real.exp (7 / 9 : ℝ) * (Real.sqrt (Real.pi / 2) * Real.exp (-(16 / 9 : ℝ))) := by
    linarith
  nlinarith
