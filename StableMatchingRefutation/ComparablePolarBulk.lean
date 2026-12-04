module

public import StableMatchingRefutation.ComparablePolarGeometry
public import StableMatchingRefutation.ComparableBulkAssembly

/-! # Sharp row estimate for the actual polar integrand -/

@[expose] public section

open MeasureTheory Set StableMarriage
open scoped ENNReal
namespace StableMatchingRefutation
namespace ComparablePolar

/-- On typical angles the actual directed pair's polar integrand obeys the sharp
row-product bound. Outside the original upper faces the integrand is exactly zero. -/
theorem rowIntegrand_decode_le_bulk {n m : ℕ} (A B : Matching n)
    (e : Fin m ≃ PairMovedWoman A B) {s t ε : ℝ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hs : 0 < s) (ht : 0 ≤ t) (a : Vec n × Vec m)
    (hp : ∀ j, 0 ≤ a.1 j) (hq : ∀ j, 0 ≤ a.2 j)
    (hp1 : ∑ j, a.1 j = 1) (hq1 : ∑ j, a.2 j = 1)
    (hbulk : a ∈ comparableAngularBulk (movedEmbedding e) ε)
    (hτ : 2 * comparableAngleCap n < 1)
    (hδ : 48 * (3 * comparableAngleCap n / (1 - 2 * comparableAngleCap n)) ≤ 1) :
    rowIntegrand A B e (decode s t a) ≤
      ENNReal.ofReal (comparableSharpFactor n m (s / (s + t)) ε * ((s+t)⁻¹)^n * (s⁻¹)^m) := by
  let M := Finset.univ.filter fun i ↦ A i ≠ B i
  have hx : 0 < s+t := add_pos_of_pos_of_nonneg hs ht
  have ha : s / (s+t) ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hs.le hx.le,
    (div_le_one hx).mpr (le_add_of_nonneg_right ht)⟩
  unfold rowIntegrand gapIntegrand
  by_cases hcut : decode s t a ∈ gapCut ((fun j : PairMovedWoman A B ↦ j.val) ∘ e)
  · rw [indicator_of_mem hcut]
    exact comparableRows_product_le_bulk A B (decodedFemale A B e s t a) M (by simp [M])
      (movedMen_card e) (movedEmbedding e) a.1 a.2 hn hm hx hs ha hp hq hp1 hq1
      (fun j ↦ ⟨(decodedFemale_unit A B e hs.le ht a hp hq hcut j).1,
        (decodedFemale_unit A B e hs.le ht a hp hq hcut j).2.1⟩)
      (decodedFemale_worse A B e hx.ne' a) (decodedFemale_min A B e s t a) hbulk hτ hδ
  · rw [indicator_of_notMem hcut]
    exact zero_le

end ComparablePolar
end StableMatchingRefutation
