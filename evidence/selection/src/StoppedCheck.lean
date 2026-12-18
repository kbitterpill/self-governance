import StoppedAllocation

/-!
# Stopped-process comparison

cost_explicit takes the displayed limiting inequality as its sole
substantive premise. cost_of_allocations derives that inequality from
a convergent sequence of finite beta allocations.
-/

namespace SelectionStop

#print axioms integral_I
#print axioms integral_J
#print axioms missing_bound
#print axioms early_bound
#print axioms large_bound
#print axioms short_bound
#print axioms analytic_threshold
#print axioms cost_explicit
#print axioms competition_cost
#print axioms hit_capacity
#print axioms reference_limit
#print axioms beta_log
#print axioms beta_entropy
#print axioms drift_bound
#print axioms Allocation.finite_test
#print axioms stopped_of_allocations
#print axioms cost_of_allocations

end SelectionStop
