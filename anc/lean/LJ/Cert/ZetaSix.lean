import LJCheck.Model

/-! A certified enclosure of the lattice sum `Z(6)`, for the decimal values of `a` and `e`. -/

namespace LJCheck

/-- `6.3758815528298 ≤ Z(6) ≤ 6.3758815528299`, from the points with `|m| + |n| ≤ 4000`. -/
def zetaSixCheck : Bool :=
  let z := zetaR 3 4000
  decide (63758815528298 * unit ≤ 10000000000000 * (z.mid - (z.rad : Int))) &&
    decide (10000000000000 * (z.mid + (z.rad : Int)) ≤ 63758815528299 * unit)

theorem zetaSix_ok : zetaSixCheck = true := by native_decide

end LJCheck
