import LJ.Cert.Data
import LJCheck.Pure

/-! Pure power `r⁻¹²`: sign cells, side 1, group A. -/

namespace LJCert

theorem pureCells1A : LJCheck.pureCells quadS refPS 1 16
    ((List.range 15).map LJCheck.nodeNat) 120832 = true := by native_decide

end LJCert
