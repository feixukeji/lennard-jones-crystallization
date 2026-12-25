import LJ.Cert.Data
import LJCheck.Pure

/-! Pure power `r⁻¹²`: sign cells, side 1, group C. -/

namespace LJCert

theorem pureCells1C : LJCheck.pureCells quadS refPS 1 247808
    ((List.range' 30 15).map LJCheck.nodeNat) 366592 = true := by native_decide

end LJCert
