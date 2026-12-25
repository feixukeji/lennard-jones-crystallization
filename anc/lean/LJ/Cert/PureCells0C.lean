import LJ.Cert.Data
import LJCheck.Pure

/-! Pure power `r⁻¹²`: sign cells, side 0, group C. -/

namespace LJCert

theorem pureCells0C : LJCheck.pureCells quadS refPS 0 247808
    ((List.range' 30 15).map LJCheck.nodeNat) 366592 = true := by native_decide

end LJCert
