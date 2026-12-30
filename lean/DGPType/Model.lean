import DGPType.Model.PrdsLaws
import DGPType.Model.ExprLaws
import DGPType.Model.MomentLaws
import DGPType.Model.DGPLaws
import DGPType.Model.BanditLaws
import DGPType.Model.SymLaws
import DGPType.Model.PValueLaws
import DGPType.Model.T1VecLaws
import DGPType.Model.RegLaws
import DGPType.Model.SlopeLaws
import DGPType.Model.GlmLaws
import DGPType.Model.Tier3Laws
import DGPType.Model.CondIndepLaws
import DGPType.Model.ClusterCondIndep
import DGPType.Model.PropLaws

/-!
# DGPType.Model

The canonical denotation `canonical : ProbSemantics`: every predicate is the concrete
Mathlib statement of `DGPType.Model.Basic` and every law is a theorem of
`DGPType.Model.ExprLaws` / `DGPType.Model.DGPLaws`. In particular the laws are jointly
satisfiable, and `check_sound` / `check_refute_sound` hold for the concrete semantics with no
remaining hypotheses.
-/

namespace DGPType.Model

/-- Semantics of `Contract.namedCoef`: the `linearVec` arm (OLS / median coefficients,
`DgpRegCoef`) and the `glmVec` arm (GLM coefficients, `DgpGlmCoef`); `False` elsewhere. -/
def DgpNamedCoef : DGP → String → ℕ → ℚ → Prop
  | q@(.linearVec ..), name, j, v => DgpRegCoef q name j v
  | q@(.glmVec ..), name, j, v => DgpGlmCoef q name j v
  | _, _, _, _ => False

noncomputable def canonical : ProbSemantics where
  exprSupport := ExprSupport
  exprBounded := ExprBounded
  exprInLp := ExprInLp
  exprHasMean := ExprHasMean
  exprNonDegenerate := ExprNonDegenerate
  exprIndep := ExprIndep
  exprUncorr := ExprUncorr
  exprFullSupport := ExprFullSupport
  exprExpAllLp := ExprExpAllLp
  exprSymZero := ExprSymZero
  dgpRowExchangeable := DgpRowExchangeableX
  dgpClusterIndep := DgpClusterIndepX
  dgpNamedTarget := DgpNamedTarget
  draw_support; draw_logistic_support; draw_bounded; draw_inLp; draw_hasMean; draw_nonDegenerate
  draw_fullSupport; draw_expAllLp; draw_hasSecondMean; draw_symZero; support_const; support_add
  support_scale; support_mul; support_logistic; support_clip; support_tanh; support_exp
  support_sqrtScale; support_mono; bounded_const; bounded_add; not_bounded_add_left
  not_bounded_add_right; bounded_scale_zero; bounded_scale; not_bounded_scale; bounded_mul
  bounded_logistic; bounded_clip; bounded_tanh; bounded_exp; not_bounded_exp_of_fullSupport
  bounded_sqrtScale_zero; bounded_sqrtScale; not_bounded_sqrtScale; inLp_of_bounded; inLp_add
  not_inLp_add_left; not_inLp_add_right; inLp_scale; not_inLp_scale; inLp_sqrtScale
  not_inLp_sqrtScale; inLp_mul_bounded_left; inLp_mul_bounded_right; inLp_mul_indep; inLp_mul_holder
  not_inLp_mul_self; indep_of_disjoint; hasMean_const; hasMean_add; hasMean_scale; hasMean_sqrtScale
  nonDegen_scale; nonDegen_sqrtScale; nonDegen_add_left; nonDegen_add_right; uncorr_add
  uncorr_indep; uncorr_mul_left; uncorr_mul_right
  iid_exchangeable := fun n e h1 h2 => Or.inl (iid_exchangeable n e h1 h2)
  constBroadcast_exchangeable := fun G m d h1 h2 h3 =>
    Or.inl (constBroadcast_exchangeable G m d h1 h2 h3)
  iid_clusterIndep := fun n minG e h1 h2 => Or.inl (iid_clusterIndep n minG e h1 h2)
  clustered_clusterIndep := fun G m minG xl eC eR h1 h2 h3 h4 =>
    Or.inl (clustered_clusterIndep G m minG xl eC eR h1 h2 h3 h4)
  linearClustered_clusterIndep := fun G m minG xl b0 b1 eX eU eE h1 h2 h3 h4 h5 =>
    Or.inl (linearClustered_clusterIndep G m minG xl b0 b1 eX eU eE h1 h2 h3 h4 h5)
  clusterLinear_clusterIndep := fun sizes cids b0 b1 x u minG h1 h2 h3 =>
    Or.inl (clusterLinear_clusterIndep sizes cids b0 b1 x u minG h1 h2 h3)
  constBroadcast_not_clusterIndep := fun G m minG d h1 h2 h3 hc =>
    hc.elim (constBroadcast_not_clusterIndep G m minG d h1 h2 h3) fun h =>
      h.elim (fun ⟨_, _, hq, _⟩ => nomatch hq) fun ⟨_, _, _, _, hq, _⟩ => nomatch hq
  not_clusterIndep_of_few; namedTarget_unique
  exprCovSign := ExprCovSign
  covSign_comm; covSign_add; covSign_of_monoIn; not_olsSlope_clusterLinear
  not_olsSlope_linearClustered
  olsSlope_linearClustered; olsSlope_clusterLinear; fullSupport_scale; fullSupport_sqrtScale
  fullSupport_add_left; fullSupport_add_right; not_support_logistic_of_fullSupport; expAllLp_const
  expAllLp_of_bounded; expAllLp_scale; expAllLp_sqrtScale; expAllLp_add; inLp_exp_of_expAllLp
  potentialOutcomes_exchangeable := fun n eX eProp eY0 eY1 h1 h2 h3 h4 h5 =>
    Or.inl (potentialOutcomes_exchangeable n eX eProp eY0 eY1 h1 h2 h3 h4 h5)
  potentialOutcomes_clusterIndep := fun n minG eX eProp eY0 eY1 h1 h2 h3 h4 h5 =>
    Or.inl (potentialOutcomes_clusterIndep n minG eX eProp eY0 eY1 h1 h2 h3 h4 h5)
  hasMean_sub_self; hasMean_sub_add_left; hasMean_sub_add_right; ate_potentialOutcomes
  not_ate_potentialOutcomes_of_fullSupport
  twoSample_exchangeable := fun n1 n2 e h1 h2 h3 =>
    Or.inl (twoSample_exchangeable n1 n2 e h1 h2 h3)
  twoSample_clusterIndep := fun n1 n2 minG e h1 h2 h3 h4 =>
    Or.inl (twoSample_clusterIndep n1 n2 minG e h1 h2 h3 h4)
  hasMean_inLp := fun _ _ h => by simpa [ExprInLp] using MeasureTheory.memLp_one_iff_integrable.mpr h.1
  meanDiff_twoSample
  glm_exchangeable := fun n eX eEta b1 h1 h2 h3 => Or.inl (glm_exchangeable n eX eEta b1 h1 h2 h3)
  glm_clusterIndep := fun n minG eX eEta b1 h1 h2 h3 =>
    Or.inl (glm_clusterIndep n minG eX eEta b1 h1 h2 h3)
  glmSlope_glm; not_glmSlope_glm_of_unbounded
  banditOPE_exchangeable := fun n eProp eReward h1 h2 h3 =>
    Or.inl (banditOPE_exchangeable n eProp eReward h1 h2 h3)
  banditOPE_clusterIndep := fun n minG eProp eReward h1 h2 h3 =>
    Or.inl (banditOPE_clusterIndep n minG eProp eReward h1 h2 h3)
  policyValue_banditOPE; not_policyValue_banditOPE_of_fullSupport; support_abs; support_ncdf
  support_sin; support_ind; support_center; bounded_abs; not_bounded_abs; bounded_ncdf; bounded_sin
  bounded_ind; bounded_center; not_bounded_center; inLp_abs; not_inLp_abs; inLp_center
  not_inLp_center; fullSupport_center; expAllLp_center; nonDegen_ind; nonDegen_center
  symZero_const_zero; symZero_scale; symZero_sqrtScale; symZero_add; symZero_sin; symZero_tanh
  hasMean_mul_indep; hasMean_sin_symZero; hasMean_tanh_symZero; hasMean_center; mean_iid
  dgpOverlap := DgpOverlap
  overlap_bandit := overlap_bandit_model
  not_overlap_bandit := not_overlap_bandit_model
  policyValue_bandit := policyValue_bandit_model
  not_policyValue_bandit_zeroProp := not_policyValue_bandit_zeroProp_model
  not_policyValue_bandit_value := not_policyValue_bandit_value_model
  exprSymmetric := ExprSymmetric
  symmetric_zero_iff; symmetric_unique; draw_symmetric; symmetric_const; symmetric_scale
  symmetric_sqrtScale; symmetric_add; symmetric_exchDiff; symmetric_exchDiff'; symmetric_sin
  symmetric_tanh; symmetric_logistic; symmetric_ncdf; symmetric_clip
  dgpNullsUniform := DgpNullsUniform
  nullsUniform_gaussianPValues
  dgpPrds := DgpPrds
  prds_gaussianPValues
  not_prds_gaussianPValues := fun m mu bs rho i j hv hn hi hj hij hmu hb =>
    not_prds_gaussianPValues m mu bs rho hv hn i j hi hj hij hmu hb
  exprAffNormal := ExprAffNormal
  exprGaussian := ExprGaussian
  exprJointGaussian := ExprJointGaussian
  exprEqLaw := ExprEqLaw
  exprVar := ExprVar
  exprEqScale := ExprEqScale
  affNormal_draw; affNormal_const; affNormal_scale; affNormal_sqrtScale; affNormal_add
  gaussian_of_affNormal; jointGaussian_of_affNormal; not_gaussian_of_bounded
  not_jointGaussian_of_component; eqLaw_rename; not_eqLaw_of_hasMean; not_eqLaw_of_var
  var_draw_normal; var_const; var_scale; var_sqrtScale; var_add_indep; eqScale_of_var
  not_eqScale_of_var; iidVec_exchangeable; iidVec_clusterIndep; twoSample_exchangeable_of_eqLaw
  eqLaw_of_twoSample_exchangeable; twoSample_clusterIndep_general
  dgpNamedCoef := DgpNamedCoef
  exprsAffIndep := ExprsAffIndep
  affIndep_of_check
  exprLocalMass := ExprLocalMass
  localMass_of_massCenter := localMass_of_check
  nonDegen_exp; nonDegen_logistic; nonDegen_tanh; nonDegen_ncdf
  dgpHuberCoef := DgpHuberCoef
  linearVec_exchangeable; linearVec_clusterIndep; olsCoef_zero_iff; olsCoef_pos_iff
  uncorr_of_disjoint; medianCoef_iff; huberCoef_iff; not_namedCoef_linearVec_gt
  not_huberCoef_linearVec_gt; not_namedCoef_linearVec_singular; not_huberCoef_linearVec_singular
  inLp_of_olsCoef; inLp_of_medianCoef; inLp_of_huberCoef; glmCoef_glmVec; not_glmCoef_glmVec
  dgpStationary := DgpStationary
  dgpIndepCensoring := DgpIndepCensoring
  dgpWeightedExchangeable := DgpWeightedExchangeable
  survivalCox_exchangeable := fun n xs b0 b eC h1 h2 h3 h4 h5 =>
    Or.inl (survivalCox_exchangeable n xs b0 b eC h1 h2 h3 h4 h5)
  survivalCox_clusterIndep := fun n minG xs b0 b eC h1 h2 h3 h4 h5 =>
    Or.inl (survivalCox_clusterIndep n minG xs b0 b eC h1 h2 h3 h4 h5)
  multinomialLogit_exchangeable := fun n xs etas h1 h2 h3 h4 =>
    Or.inl (multinomialLogit_exchangeable n xs etas h1 h2 h3 h4)
  multinomialLogit_clusterIndep := fun n minG xs etas h1 h2 h3 h4 =>
    Or.inl (multinomialLogit_clusterIndep n minG xs etas h1 h2 h3 h4)
  overlap_multinomialLogit; not_overlap_multinomialLogit_nonpos
  not_overlap_multinomialLogit_fullSupport; stationary_ar1; not_stationary_ar1_unitRoot
  not_stationary_ar1_notL2; indepCensoring_survivalCox; not_indepCensoring_survivalCox_unbounded
  weightedExchangeable_covShift; not_weightedExchangeable_covShift_notL1
  exprCondIndep := ExprCondIndep
  condIndep_of_split; not_condIndep_shared; not_condIndep_cov
  exprMeanIndep := ExprMeanIndep
  meanIndep_of_indep; meanIndep_add; meanIndep_scale; meanIndep_mul; meanIndep_mul_comm
  not_meanIndep_of_ne
  dgpClusterCondIndep := DgpClusterCondIndep
  clusterCondIndep_of_split; not_nonDegenerate_of_noDraws
  exprCorrelated := ExprCorrelated
  correlated_of_witness; not_correlated_of_indep; not_affIndep_of_singular
  exprSubGaussian := ExprSubGaussian
  subG_const; subG_normal; subG_bounded; subG_scale; subG_add; subG_mono; not_subG_of_not_inLp
  not_subG_normal
  exprNoAtoms := ExprNoAtoms
  noAtoms_draw; noAtoms_scale; noAtoms_sqrtScale; noAtoms_add_left; noAtoms_add_right; noAtoms_mul
  noAtoms_logistic; noAtoms_tanh; noAtoms_exp; noAtoms_abs; noAtoms_ncdf; noAtoms_center
  not_noAtoms_finite
  exprLipschitz := ExprLipschitz
  lipschitz_of_lip

/-- **Soundness for the concrete semantics.** A `certified` verdict means the canonical
Mathlib denotation satisfies the contract. -/
theorem check_sound_canonical (q : DGP) (c : Contract) (h : check q c = .certified) :
    canonical.satisfies q c :=
  check_sound canonical q c h

/-- **Refutation soundness for the concrete semantics.** -/
theorem check_refute_sound_canonical (q : DGP) (c : Contract) (h : check q c = .refuted) :
    ¬ canonical.satisfies q c :=
  check_refute_sound canonical q c h

end DGPType.Model
