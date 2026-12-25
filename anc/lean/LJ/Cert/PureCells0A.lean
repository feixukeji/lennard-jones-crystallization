import LJ.Cert.Data
import LJCheck.Pure

/-! Pure power `r⁻¹²`: sign cells, side 0, group A. -/

namespace LJCert

theorem pureCells0A : LJCheck.pureCells quadS refPS 0 512
    ((List.range 15).map LJCheck.nodeNat) 120832 = true := by native_decide

end LJCert
