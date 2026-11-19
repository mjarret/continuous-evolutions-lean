# Statement changes (all strengthenings)

Hypothesis-sweep wave 1 on RoundedClocksExt (2026-11-14): 22 unused section/instance binders removed in 5 files
(classes 2/3, mechanical, via `omit [...] in`; removing a hypothesis strengthens the theorem; the header text is
unchanged, so sigs.py does not list them). Full build green (logs/sweep-gate-rce-2.log). One proposed removal
(`exists_polynomial_moments`, `[Fintype ι]`) went red and was reverted.

Hypothesis-sweep wave 2 on RoundedClocksExt (2026-11-14): explicit hypotheses and header instances the proof never
uses (classes 1/5), removed; every call site updated. Docstrings citing a paper hypothesis that was dropped say so.
STRENGTHENED: RoundedClocksExt.blockMem — removed hM0 : 0 ≤ M
STRENGTHENED: RoundedClocksExt.cor_dat_discrete — removed hband : spectralWindowFamily false H a b
STRENGTHENED: RoundedClocksExt.crude_cell — removed hε : 0 ≤ ε
STRENGTHENED: RoundedClocksExt.le_widthGrid_widthIdxU — removed hw0 : 0 ≤ w
STRENGTHENED: RoundedClocksExt.widthIdxU_eventually — removed hw0 : 0 ≤ w
STRENGTHENED: RoundedClocksExt.locConstU_mono — removed _hw0 : 0 ≤ w
STRENGTHENED: RoundedClocksExt.le_widthGrid_widthIdx — removed hw0 : 0 ≤ w
STRENGTHENED: RoundedClocksExt.widthIdx_mono — removed hw0 : 0 ≤ w
STRENGTHENED: RoundedClocksExt.norm_dysonG_le — removed hg : ∀ m, Continuous (g m)
STRENGTHENED: RoundedClocksExt.mul_exp_neg_le — removed hT : 0 ≤ T
STRENGTHENED: RoundedClocksExt.sum_good_eq — removed h : SublevelComponents f δ N l r
STRENGTHENED: RoundedClocksExt.oscTerm_components — removed hT : 0 < T, hδ : 0 < δ, hAα : 0 ≤ Aα p q
STRENGTHENED: RoundedClocksExt.aliased_reduction_selected — removed _hk : k ≠ 0, _hs0 : s0 ∈ Icc 0 1 (paper hypotheses, not needed; docstring notes it)
STRENGTHENED: RoundedClocksExt.aliased_reduction_isolated — removed _hk : k ≠ 0, _hs0 : s0 ∈ Icc 0 1 (paper hypotheses, not needed; docstring notes it)
STRENGTHENED: RoundedClocksExt.contDiffOn_log_of_window — removed _hn : 2 ≤ n (paper's n ≥ 2, not needed; docstring notes it)
STRENGTHENED: RoundedClocksExt.linIndep_eigenvalues_open — removed _hc (continuity, paper hypothesis not needed; docstring notes it)
STRENGTHENED: RoundedClocksExt.linIndep_eigenvalues_dense — removed _hc (continuity, paper hypothesis not needed; docstring notes it)
STRENGTHENED: RoundedClocksExt.norm_iteratedDeriv_commutatorSeries_zero_le — removed [NeZero d]
STRENGTHENED: RoundedClocksExt.aliased_residual — removed [NeZero d]
STRENGTHENED: RoundedClocksExt.fold_shift_const — removed [NeZero d]
STRENGTHENED: RoundedClocksExt.exists_fold_pointwise_centered — removed [NeZero d]
STRENGTHENED: RoundedClocksExt.contDiffAt_walkLogIntegral — removed [NeZero d]
STRENGTHENED: RoundedClocksExt.hasFDerivAt_parametric_integral — removed [CompleteSpace F]
STRENGTHENED: RoundedClocksExt.hasFDerivAt_parametric_integral_one — removed [CompleteSpace F]
STRENGTHENED: RoundedClocksExt.circleIntegral_finset_sum — removed [CompleteSpace E]
STRENGTHENED: RoundedClocksExt.mem_spectrum_of_eigenvector — removed [CompleteSpace E]
STRENGTHENED: RoundedClocksExt.aeval_apply_of_eigenvector — removed [CompleteSpace E]
STRENGTHENED: RoundedClocksExt.norm_blockMap_le — removed hM0 from the `blockMem` membership proof inside the statement (same proposition by proof irrelevance)
Wave 2b (what the first removals exposed one level up):
STRENGTHENED: RoundedClocksExt.aliased_reduction_local — removed hk : k ≠ 0, hs0 : s0 ∈ Icc 0 1 (paper hypotheses, not needed; docstring notes it)
STRENGTHENED: RoundedClocksExt.exists_fold_pointwise — removed [NeZero d]
STRENGTHENED: RoundedClocksExt.lemma_maj_one_direction — removed [NeZero d]
STRENGTHENED: RoundedClocksExt.foldregGrid_mono — removed hw0 : 0 ≤ w
STRENGTHENED: RoundedClocksExt.locConstU_eventually — removed hw0 : 0 ≤ w
STRENGTHENED: RoundedClocksExt.locConstMono_mono — removed hw0 : 0 ≤ w
STRENGTHENED: RoundedClocksExt.thm_L1_sum_U — removed hwc0 : ∀ j, 0 ≤ wc j
STRENGTHENED: RoundedClocksExt.thm_L1_sum_mono — removed hwc0 : ∀ j, 0 ≤ wc j
STRENGTHENED: RoundedClocksExt.thm_L1_sum_halfstep_mono — removed hwc0 : ∀ j, 0 ≤ wc j
STRENGTHENED: RoundedClocksExt.thm_split_evol_mono — removed hw0 : ∀ j, 1 ≤ Kj j → 0 ≤ w j
STRENGTHENED: RoundedClocksExt.norm_dysonG_le_of_pos — removed hg : ∀ m, Continuous (g m)
STRENGTHENED: RoundedClocksExt.norm_dysonG_le_exp — removed hg : ∀ m, Continuous (g m)
STRENGTHENED: RoundedClocksExt.oscTerm_components_var — removed hT : 0 < T, hAα : 0 ≤ Aα p q

Simplify waves after the Killing merge (2026-11-14): no statement of a surviving declaration changed; no width
hypothesis restated (no `RESTATED (equivalent):` entries). Removed, unreferenced and uncited (no Lean use, not named in
any .tex, PAPER_MAP, THEOREMS, CLAIMS): the whole of `RoundedClocksExt/Order2.lean` (two sorries; nothing imported it
but the umbrella); wave 1: window_subset_Icc, proj_sandwich_sum_blocks, cellAvgL_injective, PhiOn_one_eq_adFunC,
transposeCLM_apply, mul_proj_of_decomp, summable_dysonSeries_deriv, dysonMaj_mono, continuous_linU, adFunCL_apply,
locWidthOf_nonneg, iteratedDeriv_clm_apply_const'; wave 2: blockDiag_add, frameA_blocks (= frameA_eq_fAd unfolded),
cellAvg_eigen_entry (= cellAvg_eq_fAd + ofUnitary_fAd_entry), norm_jetOn_le.

Hypothesis sweep on the merged tree (2026-11-14, working copy analysis/sweep-merged/), wave 1:
STRENGTHENED: RoundedClocksExt.norm_dysonDerivG_le — removed hg : ∀ m, Continuous (g m)
STRENGTHENED: RoundedClocksExt.summable_dysonSeries — removed hg : ∀ m, Continuous (g m)
STRENGTHENED: RoundedClocksExt.norm_smul_wordCoeff_le — removed [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] (omit; header text unchanged)
STRENGTHENED: RoundedClocksExt.exists_polynomial_moments — [Fintype ι] weakened to [Finite ι] (the proof recovers a Fintype by Fintype.ofFinite)
STRENGTHENED: Killing.trace_star_ad — removed [DecidableEq n] (omit; header text unchanged)
STRENGTHENED: Killing.trace_star_mul_eq_zero — removed [DecidableEq n] (omit; header text unchanged)
Wave 2 (one level up the call graph from wave 1):
STRENGTHENED: RoundedClocksExt.tsum_dysonDerivG_eq — removed hg : ∀ m, Continuous (g m)
STRENGTHENED: RoundedClocksExt.norm_dysonSeries_sub_one_le — removed hg : ∀ m, Continuous (g m)
STRENGTHENED: RoundedClocksExt.norm_dysonSeries_sub_partial_le — removed hg : ∀ m, Continuous (g m)
STRENGTHENED: RoundedClocksExt.summable_wordSeries — removed [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] (omit; header text unchanged)
STRENGTHENED: RoundedClocksExt.norm_wordSeries_le — removed [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] (omit; header text unchanged)

Driver 6, pass 1 (2026-11-14), items (12)-(14). No existing statement changed or weakened.
ADDED (item 13, non-aliasing): `X_of_isUnit` for X in cellCoeffOn_PhiOn_eq_zero, PhiOn_unique_all, contDiffOn_PhiOn (these
three drop the unused hH), PhiOn_isHermitian, all_orders_on, all_orders_interval (AllOrdersInterval); one_cell_uniform_on,
global_of_cells_on, all_orders_global_on, all_orders_global_halfstep_on, thm_all (AllOrdersIntervalAnalytic);
end_factors_sub_one_le, thm_all_full (AllOrdersEndFactors). Each takes `hunit : ∀ s ∈ D, IsUnit (cellAvgL (H s))` in
place of `{w} (hw : w < 2π) (hwidth : …)`; the width versions keep their statements and are now one-line specializations
(`isUnit_cellAvgL_of_hermitian`). STRENGTHENED (13d, plain substitution, same mechanism): corrGen_sub_le,
corrGen_iteratedDerivWithin_bound, PhiOn_flat_on, PhiOn_flat, corrGen_flat (AllOrdersCorDat), end_factors_sub_one_le_flat
(AllOrdersCorDatFlat), cor_dat_continuous, cor_dat_discrete, cor_dat_of_lemUnif (AllOrdersCorDatReduce), cor_dat
(AllOrdersLemUnif), eigenstate_agreement (AllOrdersEigenstate) each gain an `_of_isUnit` form; originals unchanged.
REMOVED duplicate: RoundedClocksExt.contDiffOn_PhiOn_of_isUnit in AllOrdersJetLocality (identical statement, now in
AllOrdersInterval under the same name; its three call sites unchanged).
ADDED (item 13b, AllOrdersIntervalAnalytic / AllOrdersEndFactors): one_cell_uniform_on_abs, global_of_cells_on_abs,
all_orders_global_on_abs, all_orders_global_halfstep_on_abs, end_factors_sub_one_le_abs take an arbitrary correction
family Φ (C^∞, Hermitian, cell condition at every order) instead of PhiOn; the `_of_isUnit` forms keep their statements
and are now proved from them. ADDED (AllOrdersCoupled): BlockComm, pinchL, cellAvgLB, cellAvgInvB, PhiOnB and lemmas,
isUnit_cellAvgLB_of_injOn, isUnit_cellAvgLB_of_resolution, isUnit_cellAvgLB_of_isUnit, thm_all_coupled. No existing
statement changed.

## Driver 7 pass 1 (2026-11-15): target B1
REFACTORED (statements unchanged): global_of_cells_on_abs, all_orders_global_on_abs, all_orders_global_halfstep_on_abs
(AllOrdersIntervalAnalytic.lean) and end_factors_sub_one_le_abs (AllOrdersEndFactors.lean) are now proved from new
explicit-constant cores: OneCellBound (def), global_of_cells_on_of_cell, all_orders_global_on_of_cell,
all_orders_global_halfstep_on_of_cell, end_factors_sub_one_le_of_bound. ADDED (AllOrdersUniform.lean): oneCellConst,
thmAllConst, oneCellBound_of_bound, thm_all_uniform_of_bounds, thm_all_uniform_of_continuous, sDeriv, derivWithin_slice,
contDiffOn_iteratedDerivWithin_slice, contDiffOn_PhiOn_joint, thm_all_uniform, thm_all_uniform_ball. No existing
statement changed or weakened.
REFACTORED (driver 7 pass 1, target B2; statements unchanged): nf_remainder_le, nf_evolution_le, exists_diag_evolution,
nf_evolution_diag, nf_evolution_flat, nf_frame_evolution_flat, end_factors_sub_one_le_flat_of_isUnit,
clock_sub_evolution_flat_of_isUnit are now wrappers of explicit-constant cores (nfRemConst, nf_remainder_le_of_bound,
nf_evolution_le_of_rem, exists_diag_evolution_of_bound, nf_evolution_diag_of_bound, NfDiagEvolBound, NfFlatEvolBound,
NfFrameEvolBound, nf_evolution_flat_of_const, nf_frame_evolution_flat_of_const, end_factors_sub_one_le_flat_of_bound,
clock_sub_evolution_flat_of_const). ADDED: AllOrdersTuneFixedPoint.lean, AllOrdersTuneNormalForm.lean. No statement
changed or weakened.

## Driver 7 pass 3 (2026-11-15): targets C, D
ADDED (no existing Lean statement changed or weakened): AllOrdersNormalFormUnitaryMain.lean (nf_unitary_gauge,
nfU_eq_one_of_flat, cayW_one, rescaled_intertwine_eq, rescaled_gram_eq, hermHalf_diagonal, ...),
AllOrdersDimFreeReduction.lean (thm_all_dimFree_of_bounds). PAPER RESTATED: normalform.tex thm:nf now states the
unitary Cayley gauge form that Lean proves (owner-side option 2 of target C); the earlier exponential-gauge statement is
kept verbatim as Remark rem:nfexp (paper only), so nothing is weakened.

## Driver 7, pass 4 (2026-11-15): target C original basis
* STRENGTHENED `nf_unitary_gauge` (AllOrdersNormalFormUnitaryMain.lean:232): conclusion gains the conjunct
  `∀ t ∈ [0,1], ‖nfV λ L K ε t − 1‖ ≤ 1/8 ∧ ∀ p, 0 < nfδ λ L K ε t p` (already proved inside the old proof; now exported, used
  for smoothness `contDiffOn_nfU`). Hypotheses unchanged; all old conjuncts kept.
* ADDED AllOrdersNormalFormOriginal.lean: `nf_unitary_gauge_original`, `ogG_eq_one_of_flat`, `ogΨ_comm`, `ogΨ_isHermitian`,
  `contDiffOn_ogΨ`, `contDiffOn_nfU`, `og_normal_form_eq`, `ogP_res_re`, `nfRes_shift`, `nfRes_congr`, `ogΔ_flat`, ...
* PAPER: normalform.tex gains thm:nforig (exactly the Lean statement); rem:nfexp's exponential statement moved out to
  nfexp-paper.tex (not formalized, so no longer stated); cor:exact no longer offers the exponential gauge.
  sharp.tex: "13c is equivalent to" corrected to "13c follows from" (sufficiency only).

## Driver 8, pass 1 (2026-11-15)
* No existing statement changed. ADDED: AllOrdersDriftAdjoint.lean (`adjFun`, `driftKernelG`, `nfDrift_two_eq_adjoint`, `'`),
  AllOrdersWalk.lean (walk sums, `nfDrift_two_eq_walk`, frame derivative lemmas), AllOrdersWalkDiff.lean (`hasDerivWithinAt_walkE`),
  AllOrdersWalkNF.lean (`nfRes_walkFam`, `nfDrift_eq_closedWalk`, `nfDrift_eq_closedWalk_frame`).
* ADDED: AllOrdersWalkKer.lean (`StratSmooth`, `kerClass_stratSmooth`, `nfDrift_eq_closedWalk_strat(On)`, `frame_iteratedDeriv_walkFam`). The definitions `loopK`, `aRightK`, `aLeftK` (new this pass) were made robust off range; no statement weakened.

## Driver 8, pass 2 (2026-11-15)
* No existing statement changed. ADDED: AllOrdersWalkCorr.lean (`TKer`, `TWalk`, `framed_PhiOn_walkFam`,
  `frameL_PhiOn_walkFam`, `nfDrift_PhiOn_eq_closedWalk`), AllOrdersWalkCorrUniv.lean (`corrT`, `driftKer`, `corrT_spec`,
  `nfDrift_PhiOn_eq_driftKer`, `nfDrift_PhiOn_local`), AllOrdersDriftStructure.lean (`nfDrift_PhiOn_phase`,
  `nfDrift_PhiOn_bound`), AllOrdersDriftCommuting.lean (`nfDrift_PhiOn_commute`, `nfRes_eq_of_offDiag`), AllOrdersDriftMOI.lean
  (`moiE`, `walkM_eq_moiE`, `nfDrift_PhiOn_eq_moi`), AllOrdersDriftParity.lean (`nfDrift_PhiOn_reverse`,
  `nfDrift_PhiOn_odd_of_palindrome`).
* STRENGTHENED (new companion, old kept): `PhiOn_eq_commPhi_of_isUnit` (AllOrdersDriftCommuting.lean) is `PhiOn_eq_commPhi`
  with the Hermitian + width w < 2π hypotheses replaced by IsUnit(cellAvgL (H s)) (non-aliasing); width < 2π implies it.
* STRENGTHENED (new companion, old kept; driver 8 pass 13): `PhiMagnus_eq_PhiOn_of_isUnit`, `PhiMagnus_univ_eq_Phi_of_isUnit`,
  `magnusOn_truncPhiOn_eq_of_isUnit` (AllOrdersMagnusNA.lean) are `PhiMagnus_eq_PhiOn`, `PhiMagnus_univ_eq_Phi`,
  `magnusOn_truncPhiOn_eq` with the Hermitian + width w < 2π hypotheses replaced by IsUnit(cellAvgL (H s)) (non-aliasing).

## Driver 9, pass 30 (2026-11-15)
* STRENGTHENED (conclusion extended, hypotheses unchanged): `dnf_clock_drift_flatH_gauge`
  (RoundedClocksExt/AllOrdersDiscreteNFParallel.lean) now also states that the rephased frame B has every derivative of
  order ≥ 1 equal to zero at 0 and at 1. `dnf_clock_drift_spectral` (AllOrdersDiscreteNFSpectral.lean) now also states
  that its eigenvalue branches are non-aliased at every real s and that its frame is flat at 0 and 1. Only caller of each
  updated.
* ADDED: `dnf_roundedClock_spectral`, `dnfGauge_eq_one_of_flat`, `colNormalize_one`, `evol_eigenframe_smul`
  (AllOrdersDiscreteRounded.lean); `phase_coeff_unique_complex`, `phase_frame_compare_complex`, `eigenframe_diag_phase`
  (AllOrdersPhaseCompareComplex.lean); `nfDrift_eq_discrete`, `logCoef_zero`, `cont_phase_eq`, `norm_exp_neg_I_sub_le`
  (AllOrdersDriftIdentify.lean).

## Pass 9-41 (driver 9)
* STRENGTHENED (new declaration, old one kept): `linear_response_of_ne` (AllOrdersLinearResponseNA.lean) is
  `linear_response` (AllOrdersLinearAll.lean) with `hwidth : ∀ p q, |λ_p − λ_q| < 2π` replaced by
  `hS : ∀ p q, cellSinc (λ_p − λ_q) ≠ 0` (non-aliasing; implied by the width bound). Same for
  `linRec_eq_adFunC_of_ne`, `linCoeff_succ_of_ne`, `linCoeff_zero_of_ne`, `sum_kappaHat_cellSincD_of_ne`.
* ADDED: `cellMom`, `cellStep`, `cellStep_zero`, `cellMom_zero`, `cellStep_eq_mom`, `cellMom_linCoeff`,
  `cellStep_linCoeff`, `linCoeff_eq_div`, `kappaHat_mul_cellSinc_eventually_of_ne`, `contDiffAt_kappaHat_of_ne`.

## Pass 9-42 (driver 9)
* ADDED (new file RoundedClocksExt/AllOrdersLinearGapDeriv.lean): `isOpen_cellSinc_ne`, `differentiableAt_cellStep`,
  `differentiableAt_linCoeff_of_ne`, `cellStep_linCoeff_gap_zero`, `cellStep_linCoeff_gapDeriv`. No statement changed or weakened.

## Pass 9-43 (driver 9)
* ADDED (new file RoundedClocksExt/AllOrdersQuadResponse.lean): `hasDerivAt_dysonG_smul_succ`, `hasDerivAt_cellAvgInv_line`,
  `hasDerivAt_integral_param`, `hasDerivAt_linG_succ_zero`, `quad_response`. No statement changed or weakened.

## Pass 9-44 (driver 9)
* ADDED (new file RoundedClocksExt/AllOrdersQuadUnfold.lean): `hasDerivAt_iteratedDeriv_param_fderiv`,
  `hasDerivAt_iteratedDeriv_param`, `hasDerivAt_linU_zero`, `deriv_linU_trunc_zero`. No statement changed or weakened.

## Pass 9-45 (driver 9)
* ADDED (new file RoundedClocksExt/AllOrdersQuadDuhamel.lean): `evol_real_smul_one`, `hasDerivAt_evol_line`,
  `evol_diagonal_real`, `duhamelEntryCLM`, `duhamelEntryCLM_apply`, `deriv_evol_line_diagonal_apply`.
  No statement changed or weakened.

## Pass 9-46 (driver 9)
* ADDED (new file RoundedClocksExt/AllOrdersQuadEntries.lean): `conjH_diagonal_apply`, `cellAvg_diagonal_apply`,
  `cellSinc_ne_zero_of_isUnit_diagonal`, `cellAvgInv_diagonal_apply`, `hasDerivAt_conjH_line`,
  `deriv_cellAvgL_line_apply`, `deriv_conjH_line_diagonal_apply`, `continuous_deriv_conjH_line`,
  `deriv_cellAvgInv_line_diagonal_apply`, `deriv_linU_trunc_zero_diagonal_apply`. No statement changed or weakened.
## Pass 9-47 (driver 9)
* ADDED (new file RoundedClocksExt/AllOrdersQuadGap.lean): `diagonal_add_smul_diagonal`, `deriv_cellAvgL_gap_apply`,
  `deriv_cellAvgInv_gap_apply`, `cellSinc_mul_exp_half`, `deriv_cellAvgL_frame_apply`. No statement changed or weakened.
## Pass 9-48 (driver 9)
* ADDED (new file RoundedClocksExt/AllOrdersQuadDyson.lean): `conjH_diagonal_apply'`, `linU_zero_diagonal_apply`,
  `intervalIntegral_matrix_apply`, `integral_linU_zero_diagonal_apply`, `dyson_cross_diagonal_apply`,
  `cellAvgInv_step_diagonal_apply`. No statement changed or weakened.

- pass 9-49: additions only (AllOrdersQuadIntegrals.lean); no statement changed.

## Pass 9-50
Additions only (AllOrdersQuadIntegrals.lean): partialCell_zero, orderedCell_sinc_zero, cellExpMoment, cellExpMoment_zero,
cellExpMoment_I_mul, orderedCell_exp_weighted. No statement changed.

- pass 9-51: additions only (partialCell_exp_weighted_one, orderedCell_exp_weighted_one); no statement changed.
- pass 9-52: additions only (partialCell_weighted_one_zero, orderedCell_weighted_one_zero); no statement changed.
- pass 9-53: additions only (quadLHS, quadNum, IsQuadKernel, quadRest, quadKernel_eq_div, isQuadKernel_unique, cellStep_conv_unique, deriv_linCoeff_zero, isQuadKernel_axes); no statement changed.

## Driver 10, pass 1
- ADDED (strengthened form) `linear_identity_leadOp_variation_local` RoundedClocksExt/AllOrdersQuadVariation.lean: same
  conclusion as `linear_identity_leadOp_variation`, premise weakened from NA of H + δh for all real δ to NA for |δ| < ε
  (uniform in s). The old theorem is unchanged (it is the case ε large; its premise forces h scalar, FORKS driver 10 pass 1).

## Driver 10, pass 2
- ADDED (new files, additions only): RoundedClocksExt/AllOrdersRieszMat.lean (`contDiffAt_riesz_mat`, `exists_smooth_eigProj`,
  `eigProjF`, `SimpleHerm`, `contDiff_eigProjF_comp`), RoundedClocksExt/AllOrdersLinearDiagNat.lean (`QD`, `diagF`,
  `isNatural_diagF`, `natW_diagN`, `natD_diagN_apply`, `diagN_local_antideriv`), RoundedClocksExt/AllOrdersLinearH2Rec.lean
  (`psiRec` and its steps; `psiRec_eq_PhiOn`, `psiRec_eq_PhiOn_at`, `psiRec_eq_PhiT`). No existing statement changed.
- ADDED (new file, additions only): RoundedClocksExt/AllOrdersQuadKernelForm.lean (`jetB`, `iteratedDeriv_jet_mul`,
  `iteratedDeriv_jetB`, `sum_leibniz_eq_sum_quadLHS`, `kernelForm_of_identity`). No existing statement changed.
- ADDED (new files, additions only): RoundedClocksExt/AllOrdersBlockPhiOn.lean (`cellAvg_mul_left`, `cellAvg_mul_right`,
  `blockComm_cellAvgInv`, `blockComm_PhiOn`, `offDiag_eq_zero_of_blockComm_single`, `blockComm_single_diagonal`,
  `PhiOn_offDiag_eq_zero`), RoundedClocksExt/AllOrdersQuadDiagBase.lean (`eq_diagonal_of_offDiag`,
  `iteratedDeriv_offDiag`, `isHermitian_diagonal_real`, `variation_entry_diagonal_base`). No existing statement changed.
- ADDED (driver 10 pass 3, new files, additions only): RoundedClocksExt/AllOrdersQuadMixed.lean (`sum_range_split_Icc`,
  `sum_conv_split`, `h3_algebra`, `gapDir`, `coupDir`, `gapBase`, `gapLam`, `mixedVar`, `contDiff_gapDir`, `contDiff_coupDir`,
  `isHermitian_coupDir`, `coupDir_apply_pq`, `gapDir_apply_diag`, `gapBase_eq_diagonal`, `gapLam_sub`,
  `contDiff_gapBase_param`, `gapBase_zero`, `contDiff_deriv_snd_at`, `hasDerivAt_entry_param`, `iteratedDeriv_const_mat`,
  `PhiOn_const_eq_zero`, `corrVar_const_eq`, `adFunC_one_apply`, `contDiff_iteratedDeriv_mat`,
  `iteratedDeriv_corrVar_const_apply`, `sum_quadNum_eq`, `mixedVar_identity`, `mixedVar_eq_jetB`),
  RoundedClocksExt/AllOrdersQuadGenFun.lean (`quadSer`, `quadE`, `coeff_quadSer`, `sum_antidiagonal_rev`,
  `coeff_quadSer_mul`, `coeff_quadE_mul`, `quadKernel_genfun`, `quadSer_mul_eq_iff`, `isUnit_quadE`). No existing
  statement changed.

## Driver 10 pass 4 (H5, additions only)
- ADDED RoundedClocksExt/AllOrdersApproxInverse.lean: `eq_zero_of_norm_le_mul`, `iteratedDerivWithin_eq_zero_of_norm_le`,
  `norm_sub_leading_le`, `norm_sum_pow_smul_le_of_ge`, `cDerivB`, `derivWithin_sliceB`, `contDiffOn_cDerivB`,
  `contDiffOn_iteratedDerivWithin_sliceB`, `iteratedDerivWithin_Icc_zero_eq`, `contDiffOn_iteratedDerivWithin_zero`,
  `exists_bound_iteratedDerivWithin`, `norm_sub_leading_le_joint`, `invFam`, `invDefect`, `psiStepInv`, `psiTabInv`,
  `psiInv`, `psiTabInv_eq`, `invFam_psiTab`, `psiInv_succ`, `invFam_succ`, `invFam_zero`, `exists_tube_isUnit`,
  `contDiffOn_invFam`, `invFam_isHermitian`, `contDiffOn_invDefect`, `invDefect_isHermitian`, `InvGood`,
  `invGood_zero`, `invDefect_succ_decomp`, `invStep_coeff`, `invStep_bound`, `invGood_succ`, `invGood`,
  `invFam_corrGen_le`, `psiInv_contDiffOn`, `psiInv_isHermitian`, `approx_inverse`. No existing statement changed.

- Driver 10 pass 5 (H4), additions only: RoundedClocksExt/AllOrdersDriftPrecAll.lean — `precΘU_coeff_diag`, `precΘU_commute`, `precSU_coeff_all`, `precP0`, `commute_P0_of_diag`, `entry10_of_commute_P0`, `expCoeff_commute`, `precSU_10_all`, `precLamU_coeff_all`, `eq_of_agree_all`, `prec_kernel0_all`, `prec_kernel1_all`, `prec_quadratic_all`, `prec_untuned_quadratic_all`, `nfDrift_precGap_all`, `prec_drift_allorders`, `quad_root_unique`, `sq_root_unique`, `precLamU_coeff0`, `precLamU_unique`, `precmU_unique`. No existing statement changed.

- Driver 10 pass 6 (H5), additions only: RoundedClocksExt/AllOrdersApproxInverseFull.lean — `norm_le_one_of_evolution`,
  `half_cells_flat`, `approx_inverse_full_flat`. No existing statement changed.

- Driver 10 pass 7 (H5), additions only: RoundedClocksExt/AllOrdersApproxInverseEnds.lean — `fine_cells`, `endCell` (def),
  `endCell_le`, `approx_inverse_full`. No existing statement changed.

- Driver 10 pass 8 (H5), additions only: RoundedClocksExt/AllOrdersApproxInverseUniform.lean — `InvGoodP` (def),
  `invGoodP`, `approx_inverse_uniform`, `approx_inverse_full_uniform`, `endCell_le_of_lipschitz`, `exists_lipschitz_s`
  and parametric helpers. No existing statement changed.

- Driver 10 pass 11 (2026-11-15): ADDED (no existing statement changed) `exists_fast_subseq`, `aliasedSet`, `isUnit_of_infDist_pos`, `approx_inverse_jet` (RoundedClocksExt/AllOrdersApproxInverseJet.lean).

- Driver 10 pass 12 (2026-11-16): ADDED (no existing statement changed) `SpecMargin` (def), `nonAliased_of_margin`, `margin_of_tendsto`, `approx_inverse_jet_spectral` (RoundedClocksExt/AllOrdersApproxInverseJetSpec.lean).

- Driver 10 pass 13 (2026-11-16): ADDED (no existing statement changed) `zext`, `FlatEnds`, `contDiff_zext`, `iteratedDeriv_zext`, Borel construction (`borel`, `borA`, `contDiff_borel`, `iteratedDeriv_borel_zero`, `norm_iteratedFDeriv_borel_le`), `intervalExt`, `extA`, `contDiff_intervalExt`, `intervalExt_eq`, `intervalExt_eq_zero`, `norm_iteratedFDeriv_intervalExt_le`, locality `PhiOn_congrH`, `invFam_congr`, `invDefect_congr`, `psiInv_congr`, `endCell_congr`, `isEvolution_congr_Icc`, `SpecMargin.of_eq`, and `approx_inverse_interval` (RoundedClocksExt/AllOrdersIntervalExt.lean). STRENGTHENED in effect: `approx_inverse_interval` has the hypotheses of `approx_inverse_jet_spectral` restricted to [0,1] (no support radius, no bounds off [0,1]); the old theorem is kept.

- Driver 10 pass 14 (2026-11-16): ADDED (no existing statement changed) `dCW`, `dSW` (defs), `iterDC_iterDS_comm`, `iteratedDerivWithin_slice_flat` and supporting box lemmas, `invFam_flat`, `psiInv_flat`, `invFam_psiInv_flat_eq`, `approx_inverse_clock_flat` (RoundedClocksExt/AllOrdersApproxInverseClock.lean).

- Driver 10 pass 15 (2026-11-16): ADDED (no existing statement changed) `psiInv_one_eq`, 1×1 helpers (`eq_diag₁`, `norm₁`, `mul₁`, `commute₁`, `evol₁`, `re₁`), `sqTarget`, `sqTarget_herm`, `sqTarget_contDiff`, `sqTarget_nonAliased`, `psiInv_sqTarget_one`, `sqEvol`, `sqEvol_entry`, `sqEvol_isEvolution`, `norm_exp_negI`, `scalar_gap`, `phase_gap`, `approx_inverse_clock_not_flat` (RoundedClocksExt/AllOrdersApproxInverseClockFalse.lean). The last is a REFUTATION of the literal nonflat H5 clock (a negated statement), not a change to any proved statement.

- Driver 10 pass 16 (2026-11-16): ADDED (no existing statement changed) `sum_range_succ_sq`, `orderedProd₁`, `sqShift`, `sq_clock_exact_shift` (RoundedClocksExt/AllOrdersApproxInverseClockShift.lean).

- Driver 10 pass 17 (2026-11-16): ADDED (no existing statement changed) `approx_inverse_full_pred`, `endCell_one`, `approx_inverse_clock_one` (RoundedClocksExt/AllOrdersApproxInverseClockOne.lean).

- Driver 11 pass 1 (R1/R2, drafts only; no Lean change). allorders.tex: NEW Theorem thm:allna (non-aliasing in place of the width; Lean `thm_all_nonaliased` AllOrdersNonAliased.lean:164), STRENGTHENED cor:dat and lem:flat by an NA clause (Lean `cor_dat_of_isUnit` AllOrdersLemUnif.lean:411, `PhiOn_flat_of_isUnit` AllOrdersCorDat.lean:577); prop:lin reworded ("as formal series in 1/T", x→ξ), not weakened; prop:12 unproved frame clause CUT; rem:nonunique CUT (rested on numerics). samples.tex: cor:comm STRENGTHENED (width hypotheses dropped, K≥1, as Lean `samples_cor_comm` AllOrdersSamplesComm.lean:111). resonance.tex: thm:split K′=0 display CORRECTED per F37 (¼‖F′‖ for ¼‖H′‖); thm:res threshold set corrected to "finitely many components" (as in Lean); cor:rates "in particular" sentences conditioned on all aliased crossings transversal; rem:scope(3) relabelled a conjecture. Full table: analysis/relax-tighten/INTEGRATION.md.
- Driver 11 pass 2 (drafts; Lean docstrings only). No statement changed. The proofs of allorders thm:all (uniqueness), lem:cell, thm:exp and lem:flat (non-aliasing clause), and of samples cor:comm and lem:diag, were repaired after the re-referee. The thm:allna note now says that its Lean uniqueness is in coefficient form. The resonance.tex Status paragraph now records the 2026-11-16 corrections (already logged in pass 1).
- Driver 11 pass 3 (2026-11-16). ADDED `thm_split_integral_zero_first` (RoundedClocksExt/AllOrdersSplitZero.lean:222): as `thm_split_integral_zero` but the order-0 cells are charged ∫_I B₁/4 with B₁ bounding only ‖F′‖ on I(s); STRENGTHENED in effect (weaker hypothesis on those cells), old theorem kept. Drafts: resonance.tex thm:split K′=0 display now matches it. allorders.tex thm:allna: uniqueness clause stated in coefficient form (as Lean; the evolution form, never proved under NA, is no longer claimed there). sharp.tex thm:eig: width hypothesis replaced by non-aliasing (STRENGTHENED, Lean `eigenstate_agreement_of_isUnit` AllOrdersEigenstate.lean:208). resonance.tex lem:foldreg proof: unformalized explicit J_r/Bell bound removed (statement (iv) unchanged, Lean `foldreg_iv`); thm:res: unformalized 8√E step removed, the constant's dependence list now includes the L¹ norms of the folded gap derivatives (the old dependence clause was never proved).

## Driver 11, pass 6 (2026-11-16)
* DRAFT PROPAGATION (no Lean change): allorders.tex prop:comm now states the commuting-case closed form under C^∞ and
  non-aliasing (IsUnit (cellAvgL (H s)) on [0,1]), no width; Lean `PhiOn_eq_commPhi_of_isUnit`
  (RoundedClocksExt/AllOrdersDriftCommuting.lean:37), the STRENGTHENED companion recorded under driver 8 pass 2. Stronger, not weaker.

## Driver 12, pass 1 (2026-11-17)
* ADDED, no existing statement changed. STRENGTHENED in effect (new companions; the width theorems are kept):
  - S1. `samples_one_cell_nonaliased`, `samples_global_nonaliased` (RoundedClocksExt/AllOrdersSamplesNA.lean): thm:vals (1) and (2)
    with the width `w < 2π` replaced by non-aliasing with spectral margin `η > 0` (`SpecMargin`) and a jet bound `A` on
    `‖H^{(m)}‖`, `m ≤ K+1` (m = 0 included, which the width form did not need); `C` chosen before `H` and `T`, depending on
    `K, d, A, η` (the width form's `C` is dimension-free). All `T ≥ 2`, no `T₀`. The global theorem also gives the window
    form (bulk product vs `U(T−½)U(½)⋆`). Intermediate: `samples_one_cell_of_inv`, `samples_global_of_inv` (dimension-free,
    with a bound `κ` on `‖S(ad_H)⁻¹‖` and `‖S(ad_{H/2})⁻¹‖` as hypothesis), `norm_gammaOn_le_inv`,
    `exists_cellAvgInv_bound_of_margin`, `isUnit_cellAvgL_half_of_nonAliased`.
  - S2. `cell_expansion`, `dysonG_eq_of_cells_close`, `cellHubC` (AllOrdersCellHub.lean); `cell_expansion_on`,
    `one_cell_of_cell_expansion`, `one_cell_PhiOn`, `sample_cell_expansion` (AllOrdersCellHubCor.lean).
  - S3. `evolDeriv_eq_cellAvg`, `hasFDerivAt_evol_one_cellAvg`, `bijective_evolDeriv_iff_isUnit_cellAvgL`,
    `bijective_evolDeriv_iff_nonAliased` (AllOrdersExpDeriv.lean).

## Driver 12, pass 2 (2026-11-17)
* ADDED, no existing statement changed (VERIFY12-1 fixes and S5):
  - S2 converse, STRENGTHENED in effect: `dysonG_eq_of_cells_littleO` (RoundedClocksExt/AllOrdersCellHubDerive.lean) assumes only
    `‖U_T(½) − U'_T(½)‖ = o(T^{-n})` (∀ δ > 0, eventually ≤ δ T^{-n}) instead of `≤ A' T^{-(n+1)}`; helper
    `coeff_eq_zero_of_littleO_nat`. `dysonG_eq_of_cells_close` is kept.
  - S2 corollaries with the ORIGINAL statements, proved through `cell_expansion`: `one_cell_uniform_on_finite_of_hub`
    (= `one_cell_uniform_on_finite`), `samples_one_cell_dimfree_op_of_hub` (= `samples_one_cell_dimfree_op`),
    `samples_one_cell_dimfree_of_hub` (= `samples_one_cell_dimfree`), `one_cell_uniform_dimfree_of_hub`
    (= `one_cell_uniform_dimfree_finite_I`), `lem_loc_of_hub` (= `lem_loc` with the constant `regC (locConstHub K)` in place of
    `locConstC K`; same continuity, nonnegativity, monotonicity and bound clauses). Generic regularization `regMono`, `regLine`,
    `regC` and lemmas (the `locConstC` construction for an arbitrary nonnegative `c(w,b)`); `cell_expansion_on_I`,
    `one_cell_of_cell_expansion_I` (hub on `[lo,hi]`).
  - S5. `exists_dimFree_cellAvgInv_bound_margin`, `samples_one_cell_nonaliased_dimfree`, `samples_global_nonaliased_dimfree`
    (RoundedClocksExt/AllOrdersSamplesNADimFree.lean): S1 with `C` chosen before the dimension `d` (depends on K, A, η only).
    STRENGTHENED companions of `samples_one_cell_nonaliased`, `samples_global_nonaliased` (kept).
  - S4. ADDED: `sampCoeff_neg_psiInv`, `neg_psiInv_eq_gammaOn` (s ∈ (0,1)), `invFam_eq_gamma`, `approx_inverse_gamma`
    (RoundedClocksExt/AllOrdersPsiGamma.lean); `contDiffOn_gammaOn` (γ_n smooth on D under invertibility), `neg_psiInv_eq_gammaOn_Icc`
    (s ∈ [0,1]), `invFam_eq_gamma_Icc`, `gammaFam`, `clock_congr`, `clock_invFam_eq_gammaFam`, `approx_inverse_clock_flat_gamma`,
    `approx_inverse_clock_one_gamma`, `approx_inverse_clock_not_flat_gamma` (AllOrdersPsiGammaClock.lean): the approximate-inverse
    statements restated for the optimized-sample family G + Σ T^{-n} γ_n; the originals are kept unchanged.

## Driver 13 pass 1 (2026-11-18): L1–L3 (additions only; no existing declaration changed or deleted)
  - L2. ADDED (RoundedClocksExt/AllOrdersClosedFormsNA.lean): `cellSinc'_div_cellSinc_of_ne` (S'/S = −xN wherever S(x) ≠ 0),
    `PhiOn_one_eq_commutator_of_ne`, `PhiOn_one_eq_commutator_of_nonAliased` (Φ₁ = −i[H, N(ad_H)H'] under non-aliasing at s,
    no width), `PhiOn_two_eq_ordered_of_isUnit`, `integral_uCoeffOn_one_trunc2_eq_zero_of_isUnit`, `PhiOn_two_eq_of_nonAliased`
    (the Φ₂ formula under non-aliasing on D). STRENGTHENED versions of `PhiOn_one_eq_commutator_of_hermitian`,
    `PhiOn_two_eq_of_hermitian` / `PhiOn_two_eq` (width hypothesis replaced by non-aliasing); originals kept.
  - L1. ADDED (RoundedClocksExt/AllOrdersFoldFlat.lean): `iteratedDerivWithin_comp_flat_le` (finite-order chain rule for flat
    maps), `iteratedDerivWithin_comp_flat_of_contDiffAt`, `iteratedDerivWithin_log_of_window_flat` (lem:foldreg flatness clause,
    finite order m, any s₀ ∈ [0,1]), `iteratedDerivWithin_fold_flat` (schedule form W = e^{-iH}), `iteratedDerivWithin_fold_flat_all`
    (all orders; the walk clause of thm:dat (ii)).
  - L3. ADDED (RoundedClocksExt/AllOrdersLinearIcc.lean): `exists_jet_bounds_Icc`, `exists_contDiff_hermitian_extension_Icc`
    (C^∞[0,1] Hermitian ⇒ C^∞ Hermitian extension to ℝ, via the existing Borel-lemma `intervalExt`), `linear_identity_coeff_Icc'`
    (STRENGTHENED `linear_identity_coeff_Icc`: H only C^∞ and Hermitian on [0,1]); original kept.
- Driver 14 pass 19. STRENGTHENED `RoundedClocksExt.LZ.first_order_chirp` (LZFirstMatrix.lean): hypothesis hZ
  `∀ s, HasDerivAt Z …` weakened to `∀ s ∈ Icc 0 1, HasDerivAt Z …`. STRENGTHENED `RoundedClocksExt.LZ.lz_chirp`
  (LZChirp.lean): hZ, hZt likewise restricted to s ∈ [0,1]. Conclusions unchanged.
- Driver 15 pass 1. STRENGTHENED `RoundedClocksExt.Paper.lemma_anstep` (Paper/Statements.lean): conclusion was the
  pointwise update bound only; now the conjunction of the update bound on the strip and the next-defect contraction
  (`norm_expDefect_step_le`), hypotheses extended to those of the contraction. ADDED `dysonG_congr_Icc`,
  `lemma_cellexp_on` (Lemma A.5 with cell-only continuity), `IsFold.intPart`, `corollary_fold_paper` (Statements.lean),
  `example_aliased_concrete` and helpers (Paper/AliasedExample.lean), `chirpMat_congr_offDiag`, `offDiagPhase`,
  `hasDerivAt_offDiagPhase_diag`, `offDiagPhase_diag_crit`, `lz_product_chirp_form_offDiag` (LZChirpForm.lean).

## Driver 15 pass 3 (2026-11-18)
- ADDED (lead request 14:26) `factor_count_bound`, `corollary_factor_count`, `corollary_factor_count_margin`
  (Paper/Statements.lean:337/358/376): from Theorem 5.1 (i)/(ii), for K ≥ 1 and every ε > 0 the integer
  T = max 2 ⌈(C/ε)^{1/K}⌉ makes the corrected product of T + 1 factors ε-close to U(T). No statement changed;
  later Statements.lean lines shifted by +58 and every \lean header / README row was updated.

## Driver 15 pass 7 (2026-11-18) — paper layer only (RoundedClocksExt/Paper), no mathematical change
- PRESENTATION `Paper/Basic.lean`: `Φ H n` now abbreviates the Magnus form `PhiMagnus (Icc 0 1) H n`; the Dyson
  form is `ΦDyson`; bridge `Φ_eq_ΦDyson` (non-aliased families), `correctedH_eqOn_dyson`,
  `isEvolutionOf_correctedH_iff`. Every Statements theorem mentioning `Φ`/`correctedH` is re-proved through the bridge;
  each has a non-aliasing hypothesis (directly, via width < 2π, or via a fold window), so the statements are equivalent
  to the previous ones. NEW bundles `JetBound`, `WidthHyp` (W(K,w,b)), `MarginHyp`; `IsFold.toWidth`; `ell` (ℓ_j);
  `transitionPart`, `diagonalCoeff`, `localRecursion` (names for H2.trPart/diagRule/psiRec).
- PRESENTATION `Paper/Statements.lean`: theorem_all_width, theorem_vals_width, corollary_factor_count take `WidthHyp`;
  theorem_vals_margin, corollary_factor_count_margin take `MarginHyp`; corollary_fold(_paper) take `JetBound`
  (same hypotheses, bundled). NEW `theorem_linid` = printed ℓ_j form of eq:linid (old cell form kept as
  `theorem_linid_cell`); NEW `theorem_explicit_display` (Φ_m(0) = Φ_m^tr + Σ_p φ_p P_p). Lines shifted; all
  \lean headers and README rows updated. No underlying declaration changed; nothing weakened.

- 2026-11-18 driver 15 pass 9 (paper layer only; no core declaration touched). MOVED + REBUNDLED (same mathematics):
  `RoundedClocksExt.Paper.lemma_anstep_printed` (Paper/AnStep.lean -> Paper/Statements.lean; hypotheses bundled as
  AnalyticHyp/AnalyticCorrection), `theoremC_free_arc`, `theoremC_any_hamiltonian` (Paper/SamplesAny.lean -> Statements;
  jet hypotheses bundled as JetBound), `example_aliased_concrete` (Paper/AliasedExample.lean -> Statements). Heads of the
  Appendix A wrappers written with the abbreviation ΦDysonOn D := PhiOn D (definitionally equal).
- 2026-11-18 driver 15 pass 10 (paper layer only; no core declaration touched). REBUNDLED (same mathematics; hypotheses
  packaged as structures of Paper/Basic.lean): `RoundedClocksExt.Paper.theorem_exp` (AnalyticHyp; conclusion via
  AnalyticCorrection/IsEvolutionOf/bulkProduct/propagator, definitional), `theorem_linid`, `theorem_linid_cell`
  (NonAliasedFamily), `lemma_corr`, `lemma_jet` (NonAliasedOn), `lemma_reg` (NonAliasedOn; adds Hermitian on D, the paper's
  setting), `lemma_foldreg`, `lemma_foldreg_flat` (IsWalkFold), `theorem_dat_walk` (IsWalkFold, FlatEnds W).
- 2026-11-19 driver 16 pass 1. STRENGTHENED (one conjunct added to the conclusion, nothing removed):
  `RoundedClocksExt.aliased_residual` (AllOrdersAliasedLocal.lean) and `RoundedClocksExt.LZ.lz_product_amplitude_of_firstOrder`,
  `lz_product_amplitude_width` (LZFoldBound.lean) now also export Kato's transport equation for the frame,
  `∀ s ∈ [0,1], HasDerivAt A (katoGen P P' s * A s) s` (second conjunct). Callers updated
  (AllOrdersAliasedSelected.lean pattern `⟨A, hA0, -, hAu, hPA, hres⟩`). NEW (additions only): LZFoldUnif, LZRegular, LZHam,
  LZEntryRate, LZHamEvol; `RoundedClocksExt.Paper.theorem_lz` appended at the end of Paper/Statements.lean (no existing line
  number moved); `theorem_res` docstring first line reworded ("restored 2026-11-19"), same line count, statement unchanged.

## 2026-11-19 (driver 16 pass 1, second entry): strengthenings only
- `LZ.lz_product_amplitude_of_firstOrder`, `LZ.lz_product_amplitude_width` (LZFoldBound.lean): the per-`T` conclusion gains the operator bound `‖V − A(1)·phaseDiag(−Λ(1))·(foldPhase·Zt(1)·foldPhase)‖ ≤ R/(T+1)` (width version: the energy bound over `T+1`) before the entry bounds. Added conjunct; nothing removed.
- `LZ.lz_hamiltonian`, `LZ.lz_norm_upper` (LZHamEvol/LZHamNorm): export the Kato-frame equation `HasDerivAt A (katoGen P P' s * A s) s` on `[0,1]`. Added conjunct.
- `Paper.theorem_lz`: now wraps `LZ.lz_theorem` and states all of (i) amplitude, (ii) evolution off-diagonal, (iii) lower bound for every phase θ and upper bound `‖V−U‖ ≤ L_T + C(2+log T)/T`. Strictly stronger than the earlier wrapper of `lz_hamiltonian`.

## 2026-11-19 (driver 16 pass 2): additions only; no existing statement changed
- NEW modules RoundedClocksExt/LZWinding.lean, LZWindingNorm.lean, LZEvolSharp.lean, LZIcc.lean (umbrella-imported).
  Theorem `lz` for the paper's winding fold `H − 2πΣ n_r P_r` (`lz_amplitude_winding`, `lz_hamiltonian_winding`,
  `lz_norm_upper_winding`, `lz_theorem_winding`), from the cut with no first-order hypothesis (`foldFirstOrder_winding_of_cut`,
  `lz_hamiltonian_cut`, `lz_theorem_cut`), with the printed `C/T` for the evolution (`lz_evolution_offdiag_sharp`,
  `lz_theorem_cut_sharp`), and from `H ∈ C⁴[0,1]` alone (`spectral_data_N`, `LZHolds`, `lz_theorem_R`, `lz_theorem_Icc`).
- NEW Paper entries (Paper/Statements.lean): `theorem_res_variation` (thm:res as displayed = `thm_res_var`),
  `corollary_rates` (cor:rates; same statement as `theorem_res`), `theorem_lz_cut` (winding fold, from the cut, evolution
  at `C/T`; within this pass first committed with `C(2 + log T)/T` for the evolution and then STRENGTHENED to `C/T`),
  `theorem_lz_Icc` (thm:lz under (LZ) as printed). `theorem_res` and `theorem_lz` unchanged (docstring of `theorem_lz`
  gains a pointer sentence). Line numbers below Statements.lean:643 shifted; README-LEAN rows updated.

## 2026-11-19, driver 16 pass 3 — Paper entry names (no statement weakened)
- RENAMED `Paper.theorem_lz` (conditional selected-fold form, `FoldFirstOrder` hypothesis, C(2+log T)/T evolution) to
  `Paper.theorem_lz_selected`; statement unchanged.
- `Paper.theorem_lz` now has the statement of `Paper.theorem_lz_Icc` (H ∈ C⁴[0,1] Hermitian, simple spectrum ⇒ LZHolds).
  STRENGTHENED at this name (strictly fewer hypotheses, sharper evolution bound). `theorem_lz_Icc` kept as an alias.
- `Paper.theorem_res` unchanged (rate T^(-β)): it matches the paper's printed thm:res (paper/sections/7-resonance.tex);
  docstring now states that resonance.tex numbers the same statement cor:rates and its variation form is
  `theorem_res_variation`.
