module

import Solution
import Mathlib.Util.AssertNoSorry

/-! An optional audit of the two proved declarations, independent of Challenge. -/

assert_no_sorry StableMatchingCount.concentration
assert_no_sorry StableMatchingCount.no_fixed_lognormal_limit

#print axioms StableMatchingCount.concentration
#print axioms StableMatchingCount.no_fixed_lognormal_limit
