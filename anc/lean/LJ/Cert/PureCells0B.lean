import LJ.Cert.Data
import LJCheck.Pure

/-! Pure power `r⁻¹²`: sign cells, side 0, group B. -/

namespace LJCert

theorem pureCells0B : LJCheck.pureCells quadS refPS 0 120832
    ((List.range' 15 15).map LJCheck.nodeNat) 247808 = true := by native_decide

end LJCert
