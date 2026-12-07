import GDTVerify.Horizon
import GDTVerify.BinarySearch
import GDTVerify.Chain
import GDTVerify.Minimax
import GDTVerify.WitnessTest
import GDTVerify.Margin
import GDTVerify.SixLemmas

/-! Axiom audit: every declaration below must report only propext, Classical.choice, Quot.sound. -/
#print axioms GDT.Horizon.beta_ratio_identity
#print axioms GDT.Horizon.beta_recursion
#print axioms GDT.Horizon.Im_pos
#print axioms GDT.Horizon.Im_lt
#print axioms GDT.Horizon.xm_lt
#print axioms GDT.Horizon.tv_bound
#print axioms GDT.Horizon.one_sub_div_pow_mono
#print axioms GDT.Horizon.pospart_pow_mono
#print axioms GDT.Horizon.q_mono_two
#print axioms GDT.Horizon.overlap_tv
#print axioms GDT.Horizon.overlap_pointwise
#print axioms GDT.Horizon.qm_mono
#print axioms GDT.Horizon.sphere_step_tv
#print axioms GDT.Horizon.gram_diff_le
#print axioms GDT.Horizon.margin_le_sup_dist
#print axioms GDT.Horizon.lt_of_delta_lt
#print axioms GDT.Horizon.ejs_horizon
#print axioms GDT.Horizon.ejs_stopping_rule
#print axioms GDT.Horizon.manuscript_horizon
#print axioms GDT.Horizon.manuscript_cap
#print axioms GDT.Horizon.ejs_sharper
#print axioms GDT.BinarySearch.bisect_spec
#print axioms GDT.BinarySearch.identify_capped
#print axioms GDT.BinarySearch.clog_tight
#print axioms GDT.Chain.recover_finite
#print axioms GDT.Chain.recover_infinite
#print axioms GDT.Minimax.Rule.le_one
#print axioms GDT.Minimax.Rule.integrable
#print axioms GDT.Minimax.exists_success_le
#print axioms GDT.Minimax.uniform_success
#print axioms GDT.Minimax.minimax_identical
#print axioms GDT.Minimax.limit_success_le
#print axioms GDT.WitnessTest.upper_tail
#print axioms GDT.WitnessTest.type_two
#print axioms GDT.WitnessTest.type_one
#print axioms GDT.WitnessTest.sample_size
#print axioms GDT.Margin.kf_diff_le
#print axioms GDT.Margin.margin_le_L1
#print axioms GDT.Margin.scale_constant
#print axioms GDT.Margin.tv_eighteen
#print axioms GDT.Margin.horizon_eighteen
#print axioms GDT.Six.double_factorial_identity
#print axioms GDT.Six.weight_integral
#print axioms GDT.Six.reindex
#print axioms GDT.Six.integral_Icc_pow
#print axioms GDT.Six.weight_integral_pi
#print axioms GDT.Six.step
#print axioms GDT.Six.g_le_four
#print axioms GDT.Six.doubling_sum_le_g
#print axioms GDT.Six.doubling_sum_le_four
#print axioms GDT.Six.leibniz_bound
#print axioms GDT.Six.kstar_even
