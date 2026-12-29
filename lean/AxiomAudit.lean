import DGPType

/-!
Axiom audit: run `lake env lean AxiomAudit.lean`. Every theorem below must depend only on
Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound` (no `sorryAx`).
-/

open DGPType

#print axioms Sampling.execute_restrict
#print axioms Sampling.compile_joint_law
#print axioms check_sound
#print axioms check_refute_sound
#print axioms Model.canonical
#print axioms Model.check_sound_canonical
#print axioms Model.check_refute_sound_canonical
#print axioms Dist.isProbabilityMeasure_law
#print axioms Dist.lawSupport
#print axioms Dist.lawHasMean
#print axioms Dist.lawNonDegenerate
#print axioms lawInLp_studentT_iff
#print axioms lawInLp_gamma
#print axioms not_lawBounded_normal
#print axioms not_lawBounded_studentT
#print axioms normal_logistic_not_strict
#print axioms Concrete.check_constCoin_clusterIndep_refute_sound
#print axioms isProbabilityMeasure_catLaw
#print axioms Model.banditIpw_integral
#print axioms Model.banditIpw_integral_value
#print axioms Model.policyValue_bandit_model
#print axioms Model.not_policyValue_bandit_zeroProp_model
#print axioms Model.not_policyValue_bandit_value_model
#print axioms Model.overlap_bandit_model
#print axioms Model.not_overlap_bandit_model

#print axioms Model.symmetric_zero_iff
#print axioms Model.symmetric_unique
#print axioms Model.draw_symmetric
#print axioms Model.symmetric_add
#print axioms Model.symmetric_exchDiff
#print axioms Model.symmetric_ncdf
#print axioms Model.symmetric_clip
#print axioms Model.Phi_map_gaussian
#print axioms Model.pvZ_law
#print axioms Model.nullsUniform_gaussianPValues
#print axioms Model.prds_core
#print axioms Model.prds_gaussianPValues
#print axioms Model.not_prds_gaussianPValues
#print axioms Model.eqLaw_rename
#print axioms Model.not_gaussian_of_bounded
#print axioms Model.not_jointGaussian_of_component
#print axioms Model.jointGaussian_of_affNormal
#print axioms Model.iidVec_exchangeable
#print axioms Model.iidVec_clusterIndep
#print axioms Model.twoSample_exchangeable_of_eqLaw
#print axioms Model.twoSample_clusterIndep_general
#print axioms Model.var_add_indep
#print axioms Model.not_eqLaw_of_var
#print axioms Model.affIndep_of_check
#print axioms Model.localMass_of_check
#print axioms Model.nonDegen_exp
#print axioms Model.nonDegen_logistic
#print axioms Model.nonDegen_tanh
#print axioms Model.nonDegen_ncdf
#print axioms Model.olsCoef_zero_iff
#print axioms Model.olsCoef_pos_iff
#print axioms Model.uncorr_of_disjoint
#print axioms Model.medianCoef_iff
#print axioms Model.huberCoef_iff
#print axioms Model.not_namedCoef_linearVec_singular
#print axioms Model.not_huberCoef_linearVec_singular
#print axioms Model.not_namedCoef_linearVec_gt
#print axioms Model.linearVec_exchangeable
#print axioms Model.linearVec_clusterIndep
#print axioms Model.mest_score_iff
#print axioms Model.ols_score_iff
#print axioms Model.glmCoef_glmVec
#print axioms Model.not_glmCoef_glmVec
#print axioms Model.glmScore_identified
#print axioms Model.glmMean_mix
#print axioms Model.glmRow_tower
#print axioms Model.condIndep_of_split
#print axioms Model.jointCAB_eq
#print axioms Model.not_condIndep_shared
#print axioms Model.not_condIndep_cov
#print axioms Model.cov_ne_zero_of_witness
#print axioms Model.clusterCondIndep_of_split
#print axioms Model.iCondIndepFun_rowJoint
#print axioms Model.correlated_of_witness
#print axioms Model.not_affIndep_of_singular
#print axioms Model.subG_normal
#print axioms Model.subG_bounded
#print axioms Model.subG_add
#print axioms Model.not_subG_normal
#print axioms Model.noAtoms_draw
#print axioms Model.noAtoms_mul
#print axioms Model.not_noAtoms_finite
#print axioms Model.lipschitz_of_lip
#print axioms Model.meanIndep_of_indep
#print axioms Model.meanIndep_add
#print axioms Model.meanIndep_scale
#print axioms Model.meanIndep_mul
#print axioms Model.meanIndep_mul_comm
#print axioms Model.not_meanIndep_of_ne
#print axioms Model.indepCensoring_survivalCox
